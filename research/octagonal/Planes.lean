import Twists

/-!
# Divisor tests from the two coordinate planes

Given X²+35Y²=4m with X and Y odd, the two tests look for positive
divisors of X and Y. The root required on X is of -70, the one on Y
is of -2. The size of the divisor is unrestricted.
-/

namespace Oct.Shift.Pairing

variable {m : ℕ} {t : V} {d a c u v w k l : ℤ}

def RootOf (g d : ℤ) : Prop := ∃ b : ℤ, d ∣ b^2+g

theorem model {g : ℤ} (n : 0<d) (h : 0<g) (r : RootOf g d) :
    ∃ k u v z : ℤ, 0<k ∧ 3*k^2≤4*g ∧ d*k=u^2+g*v^2 ∧ k∣z^2+g := by
  obtain ⟨b,c,e⟩ := r
  obtain ⟨k,u,v,a,f,j,z,g⟩ := Binary.reduce_binary (m:=d) h n e (by
    intro x y
    exact ⟨d*x+b*y,y,by linear_combination -y^2*e⟩)
  exact ⟨k,u,v,z,a,f,j,g⟩

theorem two_norm (n : 0<d) (r : RootOf 2 d) : ∃ u v : ℤ, d=u^2+2*v^2 := by
  obtain ⟨k,u,v,_,a,f,j,_⟩ := model n (by decide : (0:ℤ)<2) r
  have l : k=1 := by by_contra! b;nlinarith [show 2≤k by omega]
  exact ⟨u,v,by simpa [l] using j⟩

theorem on_y (b : Bad m) (p : Base m t) (z : t.z=0) (n : 0<d)
    (r : RootOf 2 d) (e : d∣t.y) (s : ¬3∣d) :
    d%3=1 ∧ ∃ u v : ℤ, d=u^2+162*v^2 := by
  obtain ⟨u,v,f⟩ := two_norm n r
  rw [f] at s e
  obtain ⟨w,h⟩ := rigid b p z u v s e
  rw [h,show u^2+2*(9*w)^2=u^2+162*w^2 by ring] at f s
  have := Binary.squares3 u
  exact ⟨by omega,u,w,f⟩

def shape70 (k l : ℤ) :=
  (k=1 ∧ l=70) ∨ (k=2 ∧ l=35) ∨ (k=5 ∧ l=14) ∨ (k=7 ∧ l=10)

theorem reduce70 (n : 0<d) (r : RootOf 70 d) :
    ∃ k l u v : ℤ, shape70 k l ∧ d=k*u^2+l*v^2 := by
  obtain ⟨k,u,v,w,a,f,j,g⟩ := model n (by decide : (0:ℤ)<70) r
  have b : k≤9 := by nlinarith
  have h : ¬3∣k := by
    intro e
    have q := e.trans g
    have := Binary.squares3 w
    omega
  have y : ¬4∣k := by
    intro e
    have q := e.trans g
    have := Binary.squares4 w
    omega
  have s : k=1 ∨ k=2 ∨ k=5 ∨ k=7 := by omega
  obtain ⟨l,t⟩ : ∃ l, shape70 k l := by
    rcases s with rfl|rfl|rfl|rfl
    · exact ⟨70,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨35,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · exact ⟨14,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩
    exact ⟨10,Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩
  have o : k*l=70 := by
    rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have c : k∣u^2 := ⟨d-l*v^2,by linear_combination -j+v^2*o⟩
  obtain ⟨x,e⟩ : k∣u := by
    rcases s with rfl|rfl|rfl|rfl
    · exact one_dvd _
    all_goals exact (show Prime (_:ℤ) by norm_num).dvd_of_dvd_pow c
  refine ⟨k,l,x,v,t,?_⟩
  apply mul_right_cancel₀ a.ne'
  rw [e] at j
  linear_combination j-v^2*o

theorem squares8 (x : ℤ) : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
  rw [sq,Int.mul_emod]
  rcases (show x%8=0 ∨ x%8=1 ∨ x%8=2 ∨ x%8=3 ∨ x%8=4 ∨ x%8=5 ∨ x%8=6 ∨ x%8=7 by omega)
    with h|h|h|h|h|h|h|h <;> rw [h] <;> decide

theorem upper (s : shape70 k l) (f : d=k*u^2+l*v^2)
    (h : d%2=1) (r : 12<d%24) (j : ¬3∣d) : ¬3∣u*v := by
  have a := squares8 u
  have c := squares8 v
  have e := square3 u
  have g := square3 v
  intro z
  have y := Int.prime_three.dvd_or_dvd z
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem changed (b : Bad m) (p : Base m t) (z : t.z=0)
    (s : a^2+280*c^2=d^2) (e : d∣t.x) : 3∣c := by
  obtain ⟨w,h⟩ := e
  have j := b.residue p
  have r : ¬3∣w := by
    intro o
    have q : 3∣t.x := h ▸ dvd_mul_of_dvd_right o _
    omega
  have y := p.odd
  have v := p.same
  have l : (a*w)^2+280*(c*w)^2=t.x^2 := by rw [h];linear_combination w^2*s
  have q : (a*w)%2=1 := by
    have parity : ∀ x : ℤ, x^2%2=x%2 := by
      intro x
      rw [sq,Int.mul_emod]
      rcases (show x%2=0 ∨ x%2=1 by omega) with e|e <;> rw [e] <;> decide
    have m₁ := parity t.x
    have m₂ := parity (a*w)
    omega
  obtain ⟨x,g,f⟩ : ∃ x : ℤ, x^2=(a*w)^2 ∧ x%4=t.y%4 := by
    by_cases u : (a*w)%4=t.y%4
    · exact ⟨_,rfl,u⟩
    exact ⟨-(a*w),by ring,by omega⟩
  have u : Base m ⟨x,t.y,c*w⟩ := by
    have g₀ := p.value
    refine ⟨?_,y,f⟩
    unfold norm at *
    dsimp
    rw [z] at g₀
    linear_combination g+l+g₀
  have t₀ := b.residue u
  dsimp at t₀
  exact (Int.prime_three.dvd_or_dvd (show 3∣c*w by omega)).resolve_right r

theorem on_x (b : Bad m) (p : Base m t) (z : t.z=0) (n : 0<d)
    (r : RootOf 70 d) (e : d∣t.x) (j : ¬3∣d) : d%24≤12 := by
  obtain ⟨k,l,u,v,s,f⟩ := reduce70 n r
  have h : d%2=1 := by
    have a := p.odd
    have g := p.same
    have q : ¬2∣d := fun y => (show ¬2∣t.x by omega) (y.trans e)
    omega
  by_contra! w
  apply upper s f h w j
  apply changed (a:=k*u^2-l*v^2) b p z _ e
  rw [f]
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring

/-- A surviving binary point has to pass every plane test
and the two-digit check at 3. -/
def Required (t : V) : Prop :=
  3 ∣ t.y ∧
  (∀ k : ℕ, ∀ u : ℤ, t.y=3^(k+1)*u → ¬3∣u →
     t.x%3=u%3 ∧ t.x%9≠((-2)^k*u)%9) ∧
  Rigid t.y ∧
  (∀ d : ℤ, 0<d → ¬3∣d → d∣t.y → RootOf 2 d →
    d%3=1 ∧ ∃ u v : ℤ, d=u^2+162*v^2) ∧
  (∀ d : ℤ, 0<d → ¬3∣d → d∣t.x → RootOf 70 d → d%24≤12)

theorem required (b : Bad m) (p : Base m t) (z : t.z=0) : Required t := by
  have j := b.residue p
  exact ⟨by omega,fun _ _ => lead b p z,rigid b p z,
    fun _ a e f g => on_y b p z a g f e,fun _ a e f g => on_x b p z a g f e⟩

theorem solves (h : Eligible m) (p : Base m t) (z : t.z=0) (f : ¬Required t) : Equation m :=
  by_contradiction fun e => f (required ⟨h,e⟩ p z)

end Oct.Shift.Pairing
