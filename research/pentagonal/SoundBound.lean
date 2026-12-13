import Frame

namespace PentaBound

/-- A solution with prescribed index on the middle square. -/
def Hit (s : Bool) (c n y : ℕ) := ∃ t k : ℕ, tri t + c*y^2 + pen s k = n

def Good (s : Bool) (c : ℕ) (two : Bool) (n : ℕ) :=
  if two then ∃ j y, j<y ∧ Hit s c n j ∧ Hit s c n y else ∃ j, Hit s c n j

def Segment (s : Bool) (c : ℕ) (two : Bool) (a b : ℕ) :=
  ∀ n, a ≤ n → n < b → Good s c two n

theorem tMask_ok (i n : ℕ) (h : (tMask i).testBit n) :
    ∃ t, tri t=n := by
  induction i with
  | zero =>
    rw [tMask,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨0,by simp [tri,h]⟩
  | succ i ih =>
    rw [tMask,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨i+1,by omega⟩

theorem pairs_ok {s : Bool} {x k n : ℕ} (h : (pairs s (tMask x) k).testBit n) :
    ∃ i j, tri i+pen s j=n := by
  induction k with
  | zero =>
    rw [pairs] at h
    obtain ⟨i,hi⟩ := tMask_ok _ _ h
    exact ⟨i,0,by simp [hi,pen]⟩
  | succ k ih =>
    rw [pairs,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨i,hi⟩ := tMask_ok _ _ h.2
      exact ⟨i,k+1,by omega⟩

theorem pair_ok {s : Bool} {c x k d n : ℕ} (h : (pairMask s x k d).testBit n) (y : ℕ) :
    Hit s c (c*y^2+n) y := by
  rw [pairMask,Nat.testBit_and,Bool.and_eq_true] at h
  obtain ⟨i,j,e⟩ := pairs_ok h.1
  exact ⟨i,j,by omega⟩

theorem next_sq (c y n : ℕ) : c*y^2+(width c y+n)=c*(y+1)^2+n := by
  unfold width; ring

theorem front_ok {s : Bool} {c x k d b i n : ℕ}
    (h : (front (pairMask s x k d) c b i).testBit n) :
    ∃ y ≤ b+i, Hit s c (c*(b+i)^2+n) y := by
  induction i generalizing n with
  | zero => rw [front] at h; exact ⟨b,le_rfl,pair_ok h b⟩
  | succ i ih =>
    rw [front,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
    rcases h with h|h
    · exact ⟨_,le_rfl,pair_ok h _⟩
    · obtain ⟨y,hy,e⟩ := ih h
      rw [next_sq] at e
      exact ⟨y,by omega,e⟩

theorem second_ok {s : Bool} {c x k d b i n : ℕ}
    (h : (second (pairMask s x k d) c b i).testBit n) :
    Good s c true (c*(b+i)^2+n) := by
  induction i generalizing n with
  | zero => simp [second] at h
  | succ i ih =>
    rw [second,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight,
      Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight] at h
    rcases h with h|h
    · have e := ih h
      rw [next_sq] at e
      exact e
    · obtain ⟨j,hj,e⟩ := front_ok h.2
      rw [next_sq] at e
      simp only [Good,↓reduceIte]
      exact ⟨j,b+i+1,by omega,e,pair_ok h.1 _⟩

theorem bit_low {n d : ℕ} (h : n<d) : (low d).testBit n = true := by
  rw [low,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true h

theorem box {s two : Bool} {c b k i x j d : ℕ}
    (h : verify two (pairMask s x j d) c b k i) :
    Segment s c two (c*(b+k)^2) (c*(b+i)^2) := by
  induction i with
  | zero =>
    intro n hn he
    have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (show b+0≤b+k by omega) 2)
    omega
  | succ i ih =>
    rw [verify,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    intro n hn he
    by_cases hi : n < c*(b+i)^2
    · exact ih h.2 n hn hi
    have hk : ¬i<k := by
      intro g
      have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (show b+(i+1)≤b+k by omega) 2)
      omega
    let t := n-c*(b+i)^2
    have ht : t < width c (b+i) := by
      have hw := next_sq c (b+i) 0
      rw [← Nat.add_assoc] at he
      unfold t
      omega
    have eq := congrArg (fun u : ℕ => u.testBit t) (h.1.resolve_left hk)
    simp only [Nat.testBit_and,bit_low ht,Bool.true_and] at eq
    rw [show n=c*(b+i)^2+t by unfold t; omega]
    cases two with
    | true => exact second_ok eq
    | false =>
      obtain ⟨y,_,e⟩ := front_ok eq
      exact ⟨y,e⟩

theorem join {s two : Bool} {c i j k : ℕ}
    (h : Segment s c two i j) (g : Segment s c two j k) : Segment s c two i k := by
  intro n hn ht
  rcases lt_or_ge n j with hj|hj
  · exact h n hn hj
  · exact g n hj ht

end PentaBound
