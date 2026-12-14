import Cones

/-!
# Finite range

This is the bitset lemma and finite computation from PR #287155,
with names adjusted for this namespace.
-/

namespace TriCount

/- Shifting masks of sums by the successive differences of the squares.
Only the implication from a set bit to a witness is needed. -/

theorem band {b k i x j d : ℕ} :
    let tri := fun t : ℕ => t*(t+1)/2
    let pen := fun z : ℕ => z*(3*z-1)/2
    let width := fun y : ℕ => (2*y+1)
    let low := fun r : ℕ => (1 <<< r) - 1
    let T : ℕ → ℕ := Nat.rec 1 (fun r t => t ||| (1 <<< tri (r+1)))
    let P : ℕ → ℕ := Nat.rec (T x) (fun r t => t ||| (T x <<< pen (r+1)))
    let A := P j &&& low d
    let B : ℕ → ℕ := Nat.rec A (fun r t => A ||| (t >>> width (b+r)))
    let ok : ℕ → Bool := Nat.rec true (fun r h =>
      let w := low (width (b+r))
      (decide (r<k) || (w &&& B r) == w) && h)
    ok i → ∀ n : ℕ, (b+k)^2≤n → n<(b+i)^2 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 := by
  intro tri pen width low T P A B ok
  let hit := fun n y : ℕ => ∃ t z, tri t+y^2+pen z=n
  have ts (l n : ℕ) (h : (T l).testBit n) : ∃ t, tri t=n := by
    induction l with
    | zero =>
      change Nat.testBit 1 n at h
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨0,h.symm⟩
    | succ l ih =>
      rw [show T (l+1)=T l ||| (1 <<< tri (l+1)) from rfl,
        Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
          Nat.testBit_one_eq_true_iff_self_eq_zero] at h
        exact ⟨l+1,by omega⟩
  have ps (l n : ℕ) (h : (P l).testBit n) : ∃ t z, tri t+pen z=n := by
    induction l with
    | zero =>
      obtain ⟨t,ht⟩ := ts x n h
      exact ⟨t,0,ht⟩
    | succ l ih =>
      rw [show P (l+1)=P l ||| (T x <<< pen (l+1)) from rfl,
        Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨t,ht⟩ := ts _ _ h.2
        exact ⟨t,l+1,by omega⟩
  have pa {n : ℕ} (h : A.testBit n) (y : ℕ) : hit (y^2+n) y := by
    rw [show A=P j &&& low d from rfl,Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨t,z,he⟩ := ps j n h.1
    exact ⟨t,z,by omega⟩
  have jump (y n : ℕ) : y^2+(width y+n)=(y+1)^2+n := by
    unfold width;ring
  have pb {l n : ℕ} (h : (B l).testBit n) : ∃ y ≤ b+l, hit ((b+l)^2+n) y := by
    induction l generalizing n with
    | zero => exact ⟨b,le_rfl,pa h b⟩
    | succ l ih =>
      rw [show B (l+1)=A ||| (B l >>> width (b+l)) from rfl,
        Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
      rcases h with h|h
      · exact ⟨_,le_rfl,pa h _⟩
      · obtain ⟨y,hy,e⟩ := ih h
        rw [jump] at e
        exact ⟨y,by omega,e⟩
  intro hc
  induction i with
  | zero =>
    intro n hn he
    have := (Nat.pow_le_pow_left (show b+0≤b+k by omega) 2)
    omega
  | succ i ih =>
    rw [show ok (i+1)=((decide (i<k) ||
        (low (width (b+i)) &&& B i) == low (width (b+i))) && ok i)
        from rfl,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    intro n hn he
    by_cases hi : n<(b+i)^2
    · exact ih hc.2 n hn hi
    have hk : ¬i<k := by
      intro g
      have := (Nat.pow_le_pow_left (show b+(i+1)≤b+k by omega) 2)
      omega
    let r := n-(b+i)^2
    have ht : r < width (b+i) := by
      have hw := jump (b+i) 0
      rw [← Nat.add_assoc] at he
      unfold r
      omega
    have low_bit : (low (width (b+i))).testBit r = true := by
      rw [show low (width (b+i))=(1 <<< width (b+i))-1 from rfl,
        Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true ht
    have eq := congrArg (fun u : ℕ => u.testBit r) (hc.1.resolve_left hk)
    simp only [Nat.testBit_and,low_bit,Bool.true_and] at eq
    rw [show n=(b+i)^2+r by unfold r;omega]
    obtain ⟨y,_,t,z,h⟩ := pb eq
    exact ⟨t,y,z,h.symm⟩

/- Every interval is checked by kernel reduction. -/

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
theorem checked (n : ℕ) (hn : n≤1000000000) :
    ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 := by
  have b0 : ∀ n : ℕ, 0≤n → n<2190400 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=0) (k:=0) (i:=1480) (x:=300) (j:=250) (d:=59505) (by decide +kernel)

  have b1 : ∀ n : ℕ, 2190400≤n → n<8761600 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=1452) (k:=28) (i:=1508) (x:=558) (j:=323) (d:=155168) (by decide +kernel)

  have b2 : ∀ n : ℕ, 8761600≤n → n<19713600 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=2932) (k:=28) (i:=1508) (x:=673) (j:=390) (d:=226362) (by decide +kernel)

  have b3 : ∀ n : ℕ, 19713600≤n → n<35046400 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=4409) (k:=31) (i:=1511) (x:=789) (j:=457) (d:=311089) (by decide +kernel)

  have b4 : ∀ n : ℕ, 35046400≤n → n<54760000 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=5889) (k:=31) (i:=1511) (x:=725) (j:=604) (d:=418774) (by decide +kernel)

  have b5 : ∀ n : ℕ, 54760000≤n → n<78854400 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=7366) (k:=34) (i:=1514) (x:=755) (j:=629) (d:=578887) (by decide +kernel)

  have b6 : ∀ n : ℕ, 78854400≤n → n<107329600 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=8844) (k:=36) (i:=1516) (x:=782) (j:=652) (d:=759955) (by decide +kernel)

  have b7 : ∀ n : ℕ, 107329600≤n → n<140185600 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=10316) (k:=44) (i:=1524) (x:=776) (j:=746) (d:=982252) (by decide +kernel)

  have b8 : ∀ n : ℕ, 140185600≤n → n<177422400 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=11802) (k:=38) (i:=1518) (x:=835) (j:=803) (d:=982628) (by decide +kernel)

  have b9 : ∀ n : ℕ, 177422400≤n → n<219040000 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=13286) (k:=34) (i:=1514) (x:=1048) (j:=873) (d:=951987) (by decide +kernel)

  have b10 : ∀ n : ℕ, 219040000≤n → n<265038400 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=14762) (k:=38) (i:=1518) (x:=1160) (j:=967) (d:=1195374) (by decide +kernel)

  have b11 : ∀ n : ℕ, 265038400≤n → n<315417600 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=16238) (k:=42) (i:=1522) (x:=958) (j:=921) (d:=1396627) (by decide +kernel)

  have b12 : ∀ n : ℕ, 315417600≤n → n<370177600 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=17729) (k:=31) (i:=1511) (x:=1254) (j:=1045) (d:=1194923) (by decide +kernel)

  have b13 : ∀ n : ℕ, 370177600≤n → n<429318400 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=19201) (k:=39) (i:=1519) (x:=1211) (j:=1009) (d:=1563089) (by decide +kernel)

  have b14 : ∀ n : ℕ, 429318400≤n → n<492840000 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=20681) (k:=39) (i:=1519) (x:=1258) (j:=1048) (d:=1658261) (by decide +kernel)

  have b15 : ∀ n : ℕ, 492840000≤n → n<560742400 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=22157) (k:=43) (i:=1523) (x:=1141) (j:=1097) (d:=2004583) (by decide +kernel)

  have b16 : ∀ n : ℕ, 560742400≤n → n<633025600 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=23641) (k:=39) (i:=1519) (x:=1303) (j:=1086) (d:=1932708) (by decide +kernel)

  have b17 : ∀ n : ℕ, 633025600≤n → n<670810000 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=25114) (k:=46) (i:=786) (x:=1255) (j:=1207) (d:=2393006) (by decide +kernel)

  have b18 : ∀ n : ℕ, 670810000≤n → n<709689600 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=25859) (k:=41) (i:=781) (x:=1362) (j:=1135) (d:=2141408) (by decide +kernel)

  have b19 : ∀ n : ℕ, 709689600≤n → n<749664400 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=26597) (k:=43) (i:=783) (x:=1321) (j:=1101) (d:=2354086) (by decide +kernel)

  have b20 : ∀ n : ℕ, 749664400≤n → n<790734400 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=27332) (k:=48) (i:=788) (x:=1203) (j:=1337) (d:=2702617) (by decide +kernel)

  have b21 : ∀ n : ℕ, 790734400≤n → n<832899600 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=28068) (k:=52) (i:=792) (x:=1183) (j:=1314) (d:=2991932) (by decide +kernel)

  have b22 : ∀ n : ℕ, 832899600≤n → n<876160000 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=28806) (k:=54) (i:=794) (x:=1348) (j:=1296) (d:=3158923) (by decide +kernel)

  have b23 : ∀ n : ℕ, 876160000≤n → n<920515600 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=29551) (k:=49) (i:=789) (x:=1329) (j:=1278) (d:=2923943) (by decide +kernel)

  have b24 : ∀ n : ℕ, 920515600≤n → n<965966400 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=30297) (k:=43) (i:=783) (x:=1322) (j:=1271) (d:=2657688) (by decide +kernel)

  have b25 : ∀ n : ℕ, 965966400≤n → n<1000014129 →
      ∃ t y z : ℕ, n=t*(t+1)/2+y^2+z*(3*z-1)/2 :=
    band (b:=31032) (k:=48) (i:=591) (x:=1535) (j:=1279) (d:=3050424) (by decide +kernel)
  by_cases hi0 : n<2190400
  · exact b0 n (by omega) hi0
  by_cases hi1 : n<8761600
  · exact b1 n (by omega) hi1
  by_cases hi2 : n<19713600
  · exact b2 n (by omega) hi2
  by_cases hi3 : n<35046400
  · exact b3 n (by omega) hi3
  by_cases hi4 : n<54760000
  · exact b4 n (by omega) hi4
  by_cases hi5 : n<78854400
  · exact b5 n (by omega) hi5
  by_cases hi6 : n<107329600
  · exact b6 n (by omega) hi6
  by_cases hi7 : n<140185600
  · exact b7 n (by omega) hi7
  by_cases hi8 : n<177422400
  · exact b8 n (by omega) hi8
  by_cases hi9 : n<219040000
  · exact b9 n (by omega) hi9
  by_cases hi10 : n<265038400
  · exact b10 n (by omega) hi10
  by_cases hi11 : n<315417600
  · exact b11 n (by omega) hi11
  by_cases hi12 : n<370177600
  · exact b12 n (by omega) hi12
  by_cases hi13 : n<429318400
  · exact b13 n (by omega) hi13
  by_cases hi14 : n<492840000
  · exact b14 n (by omega) hi14
  by_cases hi15 : n<560742400
  · exact b15 n (by omega) hi15
  by_cases hi16 : n<633025600
  · exact b16 n (by omega) hi16
  by_cases hi17 : n<670810000
  · exact b17 n (by omega) hi17
  by_cases hi18 : n<709689600
  · exact b18 n (by omega) hi18
  by_cases hi19 : n<749664400
  · exact b19 n (by omega) hi19
  by_cases hi20 : n<790734400
  · exact b20 n (by omega) hi20
  by_cases hi21 : n<832899600
  · exact b21 n (by omega) hi21
  by_cases hi22 : n<876160000
  · exact b22 n (by omega) hi22
  by_cases hi23 : n<920515600
  · exact b23 n (by omega) hi23
  by_cases hi24 : n<965966400
  · exact b24 n (by omega) hi24
  exact b25 n (by omega) (by omega)

theorem small {n : ℕ} (hn : n≤1000000000) : ¬ Gap n := by
  intro h
  obtain ⟨a,b,c,he⟩ := checked n hn
  have ht : 2*(a*(a+1)/2)=a*(a+1) := by
    have : 2 ∣ a*(a+1) := by
      rcases Nat.even_or_odd a with ⟨k,hk⟩|⟨k,hk⟩
      · exact dvd_mul_of_dvd_left (show 2 ∣ a by omega) _
      exact dvd_mul_of_dvd_right (show 2 ∣ a+1 by omega) _
    omega
  have hp : 2*(c*(3*c-1)/2)=c*(3*c-1) := by
    have : 2 ∣ c*(3*c-1) := by
      rcases Nat.even_or_odd c with ⟨k,hk⟩|⟨k,hk⟩
      · exact dvd_mul_of_dvd_left (show 2 ∣ c by omega) _
      exact dvd_mul_of_dvd_right (show 2 ∣ 3*c-1 by omega) _
    omega
  have he' : 2*n=a*(a+1)+2*b^2+c*(3*c-1) := by omega
  apply h
  refine ⟨6*c-1,2*a+1,b,?_,by omega,by omega⟩
  rcases c with _|c
  · simp only [Nat.cast_zero,mul_zero,Nat.zero_sub,add_zero] at he' ⊢
    zify at he'
    linear_combination -12*he'
  zify [show 1≤3*(c+1) by omega] at he'
  push_cast
  linear_combination -12*he'

end TriCount
