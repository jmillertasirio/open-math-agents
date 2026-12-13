import Mathlib

/-!
# A stronger finite result for A377224

To rule out a unique ordered representation it suffices to see three
different values of the middle variable among unrestricted triples.
The three masks count different indices, including both signs.
-/
namespace FiveCount

def w (i : ℕ) : ℕ :=
  let x := i/2
  if i%2=0 then x*(5*x+1)/2 else (x+1)*(5*x+4)/2

def signIndex (i : ℕ) : ℤ := if i%2=0 then (i/2:ℕ) else -((i/2:ℕ):ℤ)-1

def delta (i : ℕ) := if i%2=0 then 4*(i/2)+2 else i/2+1

theorem w_spec (i : ℕ) : 2*(w i:ℤ)=signIndex i*(5*signIndex i+1) := by
  have div (a : ℕ) (ha : Even a) : 2*((a/2:ℕ):ℤ)=(a:ℤ) := by
    obtain ⟨_,h⟩ := ha
    omega
  unfold signIndex w
  dsimp only
  split
  · rw [div _ (by rw [Nat.even_mul,Nat.even_iff,Nat.even_iff];omega)]
    push_cast
    rfl
  rw [div _ (by rw [Nat.even_mul,Nat.even_iff,Nat.even_iff];omega)]
  push_cast
  ring

theorem w_succ (i : ℕ) : w (i+1)=w i+delta i := by
  have e : (2:ℤ)*w (i+1)=2*(w i:ℤ)+2*(delta i:ℤ) := by
    rw [w_spec,w_spec]
    unfold signIndex delta
    by_cases h : i%2=0
    · rw [if_pos h,if_pos h,if_neg (show (i+1)%2≠0 by omega),
        show (i+1)/2=i/2 by omega]
      push_cast
      ring
    rw [if_neg h,if_neg h,if_pos (show (i+1)%2=0 by omega),
      show (i+1)/2=i/2+1 by omega]
    push_cast
    ring
  omega

theorem w_mono : Monotone w :=
  monotone_nat_of_le_succ (fun i => by rw [w_succ];omega)

def Supports (n i : ℕ) : Prop := ∃ t z : ℕ, 2*w t+w i+w z=n
def Rich (n : ℕ) : Prop := ∃ i j k : ℕ, i<j ∧ j<k ∧ Supports n i ∧ Supports n j ∧ Supports n k

def add (A d : ℕ) (v : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let u := v.1 >>> d
  let z := v.2.1 >>> d
  ⟨A ||| u,z ||| (A &&& u),(v.2.2 >>> d) ||| (A &&& z)⟩

theorem sweep {b k i x j d : ℕ} :
    let tri := fun t : ℕ => 2*w t
    let pen := fun z : ℕ => w z
    let width := delta
    let low := fun r : ℕ => (1 <<< r) - 1
    let T : ℕ → ℕ := Nat.rec 1 (fun r t => t ||| (1 <<< tri (r+1)))
    let P : ℕ → ℕ := Nat.rec (T x) (fun r t => t ||| (T x <<< pen (r+1)))
    let A := P j &&& low d
    let B : ℕ → ℕ × ℕ × ℕ := Nat.rec (A,0,0) (fun r t => add A (width (b+r)) t)
    let ok : ℕ → Bool := Nat.rec true (fun r h =>
      let w := low (width (b+r))
      (decide (r<k) || (w &&& (B r).2.2) == w) && h)
    ok i → ∀ n : ℕ, w (b+k)≤n → n<w (b+i) →
      Rich n := by
  intro tri pen width low T P A B ok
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
  have pa {n : ℕ} (h : A.testBit n) (y : ℕ) : Supports (w y+n) y := by
    rw [show A=P j &&& low d from rfl,Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨t,z,he⟩ := ps j n h.1
    exact ⟨t,z,by dsimp only [tri,pen] at he;omega⟩
  have jump (y n : ℕ) : w y+(width y+n)=w (y+1)+n := by
    rw [w_succ,add_assoc]
  let seen := fun s n => ∃ y ≤ s, Supports n y
  let twice := fun s n => ∃ y z : ℕ, y<z ∧ z ≤ s ∧ Supports n y ∧ Supports n z
  have pb (l n : ℕ) :
      ((B l).1.testBit n → seen (b+l) (w (b+l)+n)) ∧
      ((B l).2.1.testBit n → twice (b+l) (w (b+l)+n)) ∧
      ((B l).2.2.testBit n → Rich (w (b+l)+n)) := by
    induction l generalizing n with
    | zero =>
      change (A.testBit n → seen b (w b+n)) ∧
        (Nat.testBit 0 n → twice b (w b+n)) ∧ (Nat.testBit 0 n → Rich (w b+n))
      refine ⟨fun e => ⟨b,le_rfl,pa e b⟩,by simp,by simp⟩
    | succ l ih =>
      have u := ih (width (b+l)+n)
      rw [jump] at u
      rw [show B (l+1)=add A (width (b+l)) (B l) from rfl]
      simp only [add,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
        Bool.or_eq_true,Bool.and_eq_true]
      rw [←Nat.add_assoc b l 1]
      constructor
      · rintro (e|e)
        · exact ⟨_,le_rfl,pa e _⟩
        obtain ⟨y,a,h⟩ := u.1 e
        exact ⟨y,by omega,h⟩
      constructor
      · rintro (e|⟨a,e⟩)
        · obtain ⟨y,z,i,j,r,s⟩ := u.2.1 e
          exact ⟨y,z,i,by omega,r,s⟩
        obtain ⟨y,i,r⟩ := u.1 e
        exact ⟨y,_,by omega,le_rfl,r,pa a _⟩
      rintro (e|⟨a,e⟩)
      · exact u.2.2 e
      obtain ⟨y,z,i,j,r,s⟩ := u.2.1 e
      exact ⟨y,z,b+l+1,i,by omega,r,s,pa a _⟩
  intro hc
  induction i with
  | zero =>
    intro n hn he
    have := (w_mono (show b+0≤b+k by omega))
    omega
  | succ i ih =>
    rw [show ok (i+1)=((decide (i<k) ||
        (low (width (b+i)) &&& (B i).2.2) == low (width (b+i))) && ok i)
        from rfl,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    intro n hn he
    by_cases hi : n<w (b+i)
    · exact ih hc.2 n hn hi
    have hk : ¬i<k := by
      intro g
      have := (w_mono (show b+(i+1)≤b+k by omega))
      omega
    let r := n-w (b+i)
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
    rw [show n=w (b+i)+r by unfold r;omega]
    exact (pb i r).2.2 eq

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem interval0 (n : ℕ) (a : 87≤n) (b : n<124111767) : Rich n := by
  have t0 : ∀ n : ℕ, 87≤n → n<1042967 → Rich n :=
    sweep (b:=0) (k:=11) (i:=1291) (x:=185) (j:=260) (d:=53336) (by decide +kernel)
  have t1 : ∀ n : ℕ, 1042967≤n → n<4133847 → Rich n :=
    sweep (b:=1241) (k:=50) (i:=1330) (x:=330) (j:=337) (d:=137245) (by decide +kernel)
  have t2 : ∀ n : ℕ, 4133847≤n → n<9272727 → Rich n :=
    sweep (b:=2528) (k:=43) (i:=1323) (x:=346) (j:=558) (d:=192246) (by decide +kernel)
  have t3 : ∀ n : ℕ, 9272727≤n → n<16459607 → Rich n :=
    sweep (b:=3790) (k:=61) (i:=1341) (x:=369) (j:=696) (d:=325616) (by decide +kernel)
  have t4 : ∀ n : ℕ, 16459607≤n → n<25694487 → Rich n :=
    sweep (b:=5086) (k:=45) (i:=1325) (x:=481) (j:=677) (d:=323657) (by decide +kernel)
  have t5 : ∀ n : ℕ, 25694487≤n → n<36977367 → Rich n :=
    sweep (b:=6366) (k:=45) (i:=1325) (x:=541) (j:=762) (d:=400217) (by decide +kernel)
  have t6 : ∀ n : ℕ, 36977367≤n → n<50308247 → Rich n :=
    sweep (b:=7643) (k:=48) (i:=1328) (x:=523) (j:=843) (d:=502092) (by decide +kernel)
  have t7 : ∀ n : ℕ, 50308247≤n → n<65687127 → Rich n :=
    sweep (b:=8923) (k:=48) (i:=1328) (x:=666) (j:=938) (d:=578321) (by decide +kernel)
  have t8 : ∀ n : ℕ, 65687127≤n → n<83114007 → Rich n :=
    sweep (b:=10197) (k:=54) (i:=1334) (x:=642) (j:=1036) (d:=728270) (by decide +kernel)
  have t9 : ∀ n : ℕ, 83114007≤n → n<102588887 → Rich n :=
    sweep (b:=11481) (k:=50) (i:=1330) (x:=753) (j:=897) (d:=745701) (by decide +kernel)
  have t10 : ∀ n : ℕ, 102588887≤n → n<124111767 → Rich n :=
    sweep (b:=12760) (k:=51) (i:=1331) (x:=691) (j:=1115) (d:=853550) (by decide +kernel)
  by_cases h0 : n<1042967
  · exact t0 n (by omega) h0
  by_cases h1 : n<4133847
  · exact t1 n (by omega) h1
  by_cases h2 : n<9272727
  · exact t2 n (by omega) h2
  by_cases h3 : n<16459607
  · exact t3 n (by omega) h3
  by_cases h4 : n<25694487
  · exact t4 n (by omega) h4
  by_cases h5 : n<36977367
  · exact t5 n (by omega) h5
  by_cases h6 : n<50308247
  · exact t6 n (by omega) h6
  by_cases h7 : n<65687127
  · exact t7 n (by omega) h7
  by_cases h8 : n<83114007
  · exact t8 n (by omega) h8
  by_cases h9 : n<102588887
  · exact t9 n (by omega) h9
  exact t10 n (by omega) (by omega)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem interval1 (n : ℕ) (a : 124111767≤n) (b : n<350813367) : Rich n := by
  have t0 : ∀ n : ℕ, 124111767≤n → n<147682647 → Rich n :=
    sweep (b:=14040) (k:=51) (i:=1331) (x:=856) (j:=1019) (d:=961587) (by decide +kernel)
  have t1 : ∀ n : ℕ, 147682647≤n → n<173301527 → Rich n :=
    sweep (b:=15318) (k:=53) (i:=1333) (x:=788) (j:=1271) (d:=1065269) (by decide +kernel)
  have t2 : ∀ n : ℕ, 173301527≤n → n<200968407 → Rich n :=
    sweep (b:=16602) (k:=49) (i:=1329) (x:=816) (j:=1149) (d:=1098830) (by decide +kernel)
  have t3 : ∀ n : ℕ, 200968407≤n → n<230683287 → Rich n :=
    sweep (b:=17880) (k:=51) (i:=1331) (x:=787) (j:=1269) (d:=1176067) (by decide +kernel)
  have t4 : ∀ n : ℕ, 230683287≤n → n<246308727 → Rich n :=
    sweep (b:=19152) (k:=59) (i:=699) (x:=901) (j:=1073) (d:=1441173) (by decide +kernel)
  have t5 : ∀ n : ℕ, 246308727≤n → n<262446167 → Rich n :=
    sweep (b:=19801) (k:=50) (i:=690) (x:=983) (j:=1170) (d:=1256120) (by decide +kernel)
  have t6 : ∀ n : ℕ, 262446167≤n → n<279095607 → Rich n :=
    sweep (b:=20428) (k:=63) (i:=703) (x:=939) (j:=1118) (d:=1663637) (by decide +kernel)
  have t7 : ∀ n : ℕ, 279095607≤n → n<296257047 → Rich n :=
    sweep (b:=21080) (k:=51) (i:=691) (x:=882) (j:=1422) (d:=1396038) (by decide +kernel)
  have t8 : ∀ n : ℕ, 296257047≤n → n<313930487 → Rich n :=
    sweep (b:=21715) (k:=56) (i:=696) (x:=1002) (j:=1193) (d:=1554030) (by decide +kernel)
  have t9 : ∀ n : ℕ, 313930487≤n → n<332115927 → Rich n :=
    sweep (b:=22362) (k:=49) (i:=689) (x:=962) (j:=1355) (d:=1408655) (by decide +kernel)
  have t10 : ∀ n : ℕ, 332115927≤n → n<350813367 → Rich n :=
    sweep (b:=22992) (k:=59) (i:=699) (x:=1123) (j:=1146) (d:=1727430) (by decide +kernel)
  by_cases h0 : n<147682647
  · exact t0 n (by omega) h0
  by_cases h1 : n<173301527
  · exact t1 n (by omega) h1
  by_cases h2 : n<200968407
  · exact t2 n (by omega) h2
  by_cases h3 : n<230683287
  · exact t3 n (by omega) h3
  by_cases h4 : n<246308727
  · exact t4 n (by omega) h4
  by_cases h5 : n<262446167
  · exact t5 n (by omega) h5
  by_cases h6 : n<279095607
  · exact t6 n (by omega) h6
  by_cases h7 : n<296257047
  · exact t7 n (by omega) h7
  by_cases h8 : n<313930487
  · exact t8 n (by omega) h8
  by_cases h9 : n<332115927
  · exact t9 n (by omega) h9
  exact t10 n (by omega) (by omega)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem interval2 (n : ℕ) (a : 350813367≤n) (b : n<473750007) : Rich n := by
  have t0 : ∀ n : ℕ, 350813367≤n → n<370022807 → Rich n :=
    sweep (b:=23641) (k:=50) (i:=690) (x:=1033) (j:=1230) (d:=1503849) (by decide +kernel)
  have t1 : ∀ n : ℕ, 370022807≤n → n<379819527 → Rich n :=
    sweep (b:=24275) (k:=56) (i:=376) (x:=890) (j:=1435) (d:=1724907) (by decide +kernel)
  have t2 : ∀ n : ℕ, 379819527≤n → n<389744247 → Rich n :=
    sweep (b:=24593) (k:=58) (i:=378) (x:=1122) (j:=1145) (d:=1805549) (by decide +kernel)
  have t3 : ∀ n : ℕ, 389744247≤n → n<399796967 → Rich n :=
    sweep (b:=24922) (k:=49) (i:=369) (x:=1103) (j:=1313) (d:=1548054) (by decide +kernel)
  have t4 : ∀ n : ℕ, 399796967≤n → n<409977687 → Rich n :=
    sweep (b:=25226) (k:=65) (i:=385) (x:=1063) (j:=1266) (d:=2062037) (by decide +kernel)
  have t5 : ∀ n : ℕ, 409977687≤n → n<420286407 → Rich n :=
    sweep (b:=25559) (k:=52) (i:=372) (x:=1175) (j:=1199) (d:=1664025) (by decide +kernel)
  have t6 : ∀ n : ℕ, 420286407≤n → n<430723127 → Rich n :=
    sweep (b:=25866) (k:=65) (i:=385) (x:=1023) (j:=1218) (d:=2144184) (by decide +kernel)
  have t7 : ∀ n : ℕ, 430723127≤n → n<441287847 → Rich n :=
    sweep (b:=26192) (k:=59) (i:=379) (x:=1130) (j:=1345) (d:=1977003) (by decide +kernel)
  have t8 : ∀ n : ℕ, 441287847≤n → n<451980567 → Rich n :=
    sweep (b:=26514) (k:=57) (i:=377) (x:=983) (j:=1385) (d:=1916516) (by decide +kernel)
  have t9 : ∀ n : ℕ, 451980567≤n → n<462801287 → Rich n :=
    sweep (b:=26839) (k:=52) (i:=372) (x:=1094) (j:=1302) (d:=1813872) (by decide +kernel)
  have t10 : ∀ n : ℕ, 462801287≤n → n<473750007 → Rich n :=
    sweep (b:=27151) (k:=60) (i:=380) (x:=1070) (j:=1274) (d:=2065484) (by decide +kernel)
  by_cases h0 : n<370022807
  · exact t0 n (by omega) h0
  by_cases h1 : n<379819527
  · exact t1 n (by omega) h1
  by_cases h2 : n<389744247
  · exact t2 n (by omega) h2
  by_cases h3 : n<399796967
  · exact t3 n (by omega) h3
  by_cases h4 : n<409977687
  · exact t4 n (by omega) h4
  by_cases h5 : n<420286407
  · exact t5 n (by omega) h5
  by_cases h6 : n<430723127
  · exact t6 n (by omega) h6
  by_cases h7 : n<441287847
  · exact t7 n (by omega) h7
  by_cases h8 : n<451980567
  · exact t8 n (by omega) h8
  by_cases h9 : n<462801287
  · exact t9 n (by omega) h9
  exact t10 n (by omega) (by omega)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem interval3 (n : ℕ) (a : 473750007≤n) (b : n<565947767) : Rich n := by
  have t0 : ∀ n : ℕ, 473750007≤n → n<484826727 → Rich n :=
    sweep (b:=27472) (k:=59) (i:=379) (x:=998) (j:=1405) (d:=2055314) (by decide +kernel)
  have t1 : ∀ n : ℕ, 484826727≤n → n<496031447 → Rich n :=
    sweep (b:=27797) (k:=54) (i:=374) (x:=962) (j:=1552) (d:=1919115) (by decide +kernel)
  have t2 : ∀ n : ℕ, 496031447≤n → n<507364167 → Rich n :=
    sweep (b:=28118) (k:=53) (i:=373) (x:=1113) (j:=1325) (d:=1881269) (by decide +kernel)
  have t3 : ∀ n : ℕ, 507364167≤n → n<518824887 → Rich n :=
    sweep (b:=28427) (k:=64) (i:=384) (x:=1017) (j:=1433) (d:=2285118) (by decide +kernel)
  have t4 : ∀ n : ℕ, 518824887≤n → n<530413607 → Rich n :=
    sweep (b:=28751) (k:=60) (i:=380) (x:=1024) (j:=1442) (d:=2176613) (by decide +kernel)
  have t5 : ∀ n : ℕ, 530413607≤n → n<536255967 → Rich n :=
    sweep (b:=29078) (k:=53) (i:=213) (x:=885) (j:=1670) (d:=1912443) (by decide +kernel)
  have t6 : ∀ n : ℕ, 536255967≤n → n<542130327 → Rich n :=
    sweep (b:=29224) (k:=67) (i:=227) (x:=1272) (j:=1298) (d:=2493789) (by decide +kernel)
  have t7 : ∀ n : ℕ, 542130327≤n → n<548036687 → Rich n :=
    sweep (b:=29398) (k:=53) (i:=213) (x:=1030) (j:=1451) (d:=1974365) (by decide +kernel)
  have t8 : ∀ n : ℕ, 548036687≤n → n<553975047 → Rich n :=
    sweep (b:=29537) (k:=74) (i:=234) (x:=1185) (j:=1411) (d:=2766470) (by decide +kernel)
  have t9 : ∀ n : ℕ, 553975047≤n → n<559945407 → Rich n :=
    sweep (b:=29713) (k:=58) (i:=218) (x:=1146) (j:=1364) (d:=2167716) (by decide +kernel)
  have t10 : ∀ n : ℕ, 559945407≤n → n<565947767 → Rich n :=
    sweep (b:=29877) (k:=54) (i:=214) (x:=932) (j:=1503) (d:=2031269) (by decide +kernel)
  by_cases h0 : n<484826727
  · exact t0 n (by omega) h0
  by_cases h1 : n<496031447
  · exact t1 n (by omega) h1
  by_cases h2 : n<507364167
  · exact t2 n (by omega) h2
  by_cases h3 : n<518824887
  · exact t3 n (by omega) h3
  by_cases h4 : n<530413607
  · exact t4 n (by omega) h4
  by_cases h5 : n<536255967
  · exact t5 n (by omega) h5
  by_cases h6 : n<542130327
  · exact t6 n (by omega) h6
  by_cases h7 : n<548036687
  · exact t7 n (by omega) h7
  by_cases h8 : n<553975047
  · exact t8 n (by omega) h8
  by_cases h9 : n<559945407
  · exact t9 n (by omega) h9
  exact t10 n (by omega) (by omega)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem interval4 (n : ℕ) (a : 565947767≤n) (b : n<653340807) : Rich n := by
  have t0 : ∀ n : ℕ, 565947767≤n → n<571982127 → Rich n :=
    sweep (b:=30031) (k:=60) (i:=220) (x:=1172) (j:=1395) (d:=2315034) (by decide +kernel)
  have t1 : ∀ n : ℕ, 571982127≤n → n<578048487 → Rich n :=
    sweep (b:=30202) (k:=49) (i:=209) (x:=1189) (j:=1674) (d:=1873905) (by decide +kernel)
  have t2 : ∀ n : ℕ, 578048487≤n → n<590277207 → Rich n :=
    sweep (b:=30359) (k:=52) (i:=372) (x:=1042) (j:=1468) (d:=2032871) (by decide +kernel)
  have t3 : ∀ n : ℕ, 590277207≤n → n<602633927 → Rich n :=
    sweep (b:=30682) (k:=49) (i:=369) (x:=1065) (j:=1500) (d:=1916723) (by decide +kernel)
  have t4 : ∀ n : ℕ, 602633927≤n → n<615118647 → Rich n :=
    sweep (b:=30999) (k:=52) (i:=372) (x:=1184) (j:=1410) (d:=2040483) (by decide +kernel)
  have t5 : ∀ n : ℕ, 615118647≤n → n<621409007 → Rich n :=
    sweep (b:=31318) (k:=53) (i:=213) (x:=1205) (j:=1435) (d:=2117612) (by decide +kernel)
  have t6 : ∀ n : ℕ, 621409007≤n → n<627731367 → Rich n :=
    sweep (b:=31480) (k:=51) (i:=211) (x:=987) (j:=1592) (d:=2013553) (by decide +kernel)
  have t7 : ∀ n : ℕ, 627731367≤n → n<634085727 → Rich n :=
    sweep (b:=31638) (k:=53) (i:=213) (x:=999) (j:=1611) (d:=2123073) (by decide +kernel)
  have t8 : ∀ n : ℕ, 634085727≤n → n<640472087 → Rich n :=
    sweep (b:=31791) (k:=60) (i:=220) (x:=1199) (j:=1223) (d:=2431499) (by decide +kernel)
  have t9 : ∀ n : ℕ, 640472087≤n → n<646890447 → Rich n :=
    sweep (b:=31959) (k:=52) (i:=212) (x:=1062) (j:=1496) (d:=2148498) (by decide +kernel)
  have t10 : ∀ n : ℕ, 646890447≤n → n<653340807 → Rich n :=
    sweep (b:=32110) (k:=61) (i:=221) (x:=912) (j:=1721) (d:=2478380) (by decide +kernel)
  by_cases h0 : n<571982127
  · exact t0 n (by omega) h0
  by_cases h1 : n<578048487
  · exact t1 n (by omega) h1
  by_cases h2 : n<590277207
  · exact t2 n (by omega) h2
  by_cases h3 : n<602633927
  · exact t3 n (by omega) h3
  by_cases h4 : n<615118647
  · exact t4 n (by omega) h4
  by_cases h5 : n<621409007
  · exact t5 n (by omega) h5
  by_cases h6 : n<627731367
  · exact t6 n (by omega) h6
  by_cases h7 : n<634085727
  · exact t7 n (by omega) h7
  by_cases h8 : n<640472087
  · exact t8 n (by omega) h8
  by_cases h9 : n<646890447
  · exact t9 n (by omega) h9
  exact t10 n (by omega) (by omega)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem interval5 (n : ℕ) (a : 653340807≤n) (b : n<726406767) : Rich n := by
  have t0 : ∀ n : ℕ, 653340807≤n → n<659823167 → Rich n :=
    sweep (b:=32276) (k:=55) (i:=215) (x:=1204) (j:=1433) (d:=2247753) (by decide +kernel)
  have t1 : ∀ n : ℕ, 659823167≤n → n<666337527 → Rich n :=
    sweep (b:=32427) (k:=64) (i:=224) (x:=1032) (j:=1453) (d:=2609636) (by decide +kernel)
  have t2 : ∀ n : ℕ, 666337527≤n → n<672883887 → Rich n :=
    sweep (b:=32595) (k:=56) (i:=216) (x:=1086) (j:=1529) (d:=2312300) (by decide +kernel)
  have t3 : ∀ n : ℕ, 672883887≤n → n<679462247 → Rich n :=
    sweep (b:=32748) (k:=63) (i:=223) (x:=986) (j:=1591) (d:=2565924) (by decide +kernel)
  have t4 : ∀ n : ℕ, 679462247≤n → n<686072607 → Rich n :=
    sweep (b:=32916) (k:=55) (i:=215) (x:=1220) (j:=1452) (d:=2290082) (by decide +kernel)
  have t5 : ∀ n : ℕ, 686072607≤n → n<692714967 → Rich n :=
    sweep (b:=33070) (k:=61) (i:=221) (x:=1122) (j:=1580) (d:=2561235) (by decide +kernel)
  have t6 : ∀ n : ℕ, 692714967≤n → n<699389327 → Rich n :=
    sweep (b:=33229) (k:=62) (i:=222) (x:=1332) (j:=1359) (d:=2593887) (by decide +kernel)
  have t7 : ∀ n : ℕ, 699389327≤n → n<706095687 → Rich n :=
    sweep (b:=33394) (k:=57) (i:=217) (x:=1148) (j:=1367) (d:=2418075) (by decide +kernel)
  have t8 : ∀ n : ℕ, 706095687≤n → n<712834047 → Rich n :=
    sweep (b:=33559) (k:=52) (i:=212) (x:=1160) (j:=1381) (d:=2213831) (by decide +kernel)
  have t9 : ∀ n : ℕ, 712834047≤n → n<719604407 → Rich n :=
    sweep (b:=33710) (k:=61) (i:=221) (x:=922) (j:=1739) (d:=2561081) (by decide +kernel)
  have t10 : ∀ n : ℕ, 719604407≤n → n<726406767 → Rich n :=
    sweep (b:=33869) (k:=62) (i:=222) (x:=1247) (j:=1272) (d:=2689926) (by decide +kernel)
  by_cases h0 : n<659823167
  · exact t0 n (by omega) h0
  by_cases h1 : n<666337527
  · exact t1 n (by omega) h1
  by_cases h2 : n<672883887
  · exact t2 n (by omega) h2
  by_cases h3 : n<679462247
  · exact t3 n (by omega) h3
  by_cases h4 : n<686072607
  · exact t4 n (by omega) h4
  by_cases h5 : n<692714967
  · exact t5 n (by omega) h5
  by_cases h6 : n<699389327
  · exact t6 n (by omega) h6
  by_cases h7 : n<706095687
  · exact t7 n (by omega) h7
  by_cases h8 : n<712834047
  · exact t8 n (by omega) h8
  by_cases h9 : n<719604407
  · exact t9 n (by omega) h9
  exact t10 n (by omega) (by omega)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem interval6 (n : ℕ) (a : 726406767≤n) (b : n<803344727) : Rich n := by
  have t0 : ∀ n : ℕ, 726406767≤n → n<733241127 → Rich n :=
    sweep (b:=34027) (k:=64) (i:=224) (x:=1320) (j:=1347) (d:=2763065) (by decide +kernel)
  have t1 : ∀ n : ℕ, 733241127≤n → n<740107487 → Rich n :=
    sweep (b:=34197) (k:=54) (i:=214) (x:=1200) (j:=1429) (d:=2324705) (by decide +kernel)
  have t2 : ∀ n : ℕ, 740107487≤n → n<747005847 → Rich n :=
    sweep (b:=34353) (k:=58) (i:=218) (x:=1214) (j:=1445) (d:=2523773) (by decide +kernel)
  have t3 : ∀ n : ℕ, 747005847≤n → n<753936207 → Rich n :=
    sweep (b:=34513) (k:=58) (i:=218) (x:=1242) (j:=1479) (d:=2583201) (by decide +kernel)
  have t4 : ∀ n : ℕ, 753936207≤n → n<760898567 → Rich n :=
    sweep (b:=34670) (k:=61) (i:=221) (x:=1173) (j:=1396) (d:=2688663) (by decide +kernel)
  have t5 : ∀ n : ℕ, 760898567≤n → n<767892927 → Rich n :=
    sweep (b:=34833) (k:=58) (i:=218) (x:=1142) (j:=1609) (d:=2540799) (by decide +kernel)
  have t6 : ∀ n : ℕ, 767892927≤n → n<774919287 → Rich n :=
    sweep (b:=34980) (k:=71) (i:=231) (x:=1230) (j:=1464) (d:=3149042) (by decide +kernel)
  have t7 : ∀ n : ℕ, 774919287≤n → n<781977647 → Rich n :=
    sweep (b:=35145) (k:=66) (i:=226) (x:=1381) (j:=1409) (d:=2951015) (by decide +kernel)
  have t8 : ∀ n : ℕ, 781977647≤n → n<789068007 → Rich n :=
    sweep (b:=35311) (k:=60) (i:=220) (x:=1239) (j:=1475) (d:=2705456) (by decide +kernel)
  have t9 : ∀ n : ℕ, 789068007≤n → n<796190367 → Rich n :=
    sweep (b:=35469) (k:=62) (i:=222) (x:=1337) (j:=1364) (d:=2780144) (by decide +kernel)
  have t10 : ∀ n : ℕ, 796190367≤n → n<803344727 → Rich n :=
    sweep (b:=35638) (k:=53) (i:=213) (x:=956) (j:=1803) (d:=2385231) (by decide +kernel)
  by_cases h0 : n<733241127
  · exact t0 n (by omega) h0
  by_cases h1 : n<740107487
  · exact t1 n (by omega) h1
  by_cases h2 : n<747005847
  · exact t2 n (by omega) h2
  by_cases h3 : n<753936207
  · exact t3 n (by omega) h3
  by_cases h4 : n<760898567
  · exact t4 n (by omega) h4
  by_cases h5 : n<767892927
  · exact t5 n (by omega) h5
  by_cases h6 : n<774919287
  · exact t6 n (by omega) h6
  by_cases h7 : n<781977647
  · exact t7 n (by omega) h7
  by_cases h8 : n<789068007
  · exact t8 n (by omega) h8
  by_cases h9 : n<796190367
  · exact t9 n (by omega) h9
  exact t10 n (by omega) (by omega)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem interval7 (n : ℕ) (a : 803344727≤n) (b : n<884154687) : Rich n := by
  have t0 : ∀ n : ℕ, 803344727≤n → n<810531087 → Rich n :=
    sweep (b:=35805) (k:=46) (i:=206) (x:=1307) (j:=1556) (d:=2076879) (by decide +kernel)
  have t1 : ∀ n : ℕ, 810531087≤n → n<817749447 → Rich n :=
    sweep (b:=35953) (k:=58) (i:=218) (x:=1015) (j:=1637) (d:=2620958) (by decide +kernel)
  have t2 : ∀ n : ℕ, 817749447≤n → n<824999807 → Rich n :=
    sweep (b:=36113) (k:=58) (i:=218) (x:=1109) (j:=1562) (d:=2644605) (by decide +kernel)
  have t3 : ∀ n : ℕ, 824999807≤n → n<832282167 → Rich n :=
    sweep (b:=36277) (k:=54) (i:=214) (x:=1403) (j:=1432) (d:=2497700) (by decide +kernel)
  have t4 : ∀ n : ℕ, 832282167≤n → n<839596527 → Rich n :=
    sweep (b:=36444) (k:=47) (i:=207) (x:=1270) (j:=1512) (d:=2183295) (by decide +kernel)
  have t5 : ∀ n : ℕ, 839596527≤n → n<846942887 → Rich n :=
    sweep (b:=36598) (k:=53) (i:=213) (x:=1230) (j:=1464) (d:=2415897) (by decide +kernel)
  have t6 : ∀ n : ℕ, 846942887≤n → n<854321247 → Rich n :=
    sweep (b:=36752) (k:=59) (i:=219) (x:=1362) (j:=1390) (d:=2761424) (by decide +kernel)
  have t7 : ∀ n : ℕ, 854321247≤n → n<861731607 → Rich n :=
    sweep (b:=36914) (k:=57) (i:=217) (x:=1244) (j:=1481) (d:=2681435) (by decide +kernel)
  have t8 : ∀ n : ℕ, 861731607≤n → n<869173967 → Rich n :=
    sweep (b:=37075) (k:=56) (i:=216) (x:=1348) (j:=1376) (d:=2613866) (by decide +kernel)
  have t9 : ∀ n : ℕ, 869173967≤n → n<876648327 → Rich n :=
    sweep (b:=37231) (k:=60) (i:=220) (x:=1384) (j:=1412) (d:=2801124) (by decide +kernel)
  have t10 : ∀ n : ℕ, 876648327≤n → n<884154687 → Rich n :=
    sweep (b:=37401) (k:=50) (i:=210) (x:=1286) (j:=1531) (d:=2349299) (by decide +kernel)
  by_cases h0 : n<810531087
  · exact t0 n (by omega) h0
  by_cases h1 : n<817749447
  · exact t1 n (by omega) h1
  by_cases h2 : n<824999807
  · exact t2 n (by omega) h2
  by_cases h3 : n<832282167
  · exact t3 n (by omega) h3
  by_cases h4 : n<839596527
  · exact t4 n (by omega) h4
  by_cases h5 : n<846942887
  · exact t5 n (by omega) h5
  by_cases h6 : n<854321247
  · exact t6 n (by omega) h6
  by_cases h7 : n<861731607
  · exact t7 n (by omega) h7
  by_cases h8 : n<869173967
  · exact t8 n (by omega) h8
  by_cases h9 : n<876648327
  · exact t9 n (by omega) h9
  exact t10 n (by omega) (by omega)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem interval8 (n : ℕ) (a : 884154687≤n) (b : n<968836647) : Rich n := by
  have t0 : ∀ n : ℕ, 884154687≤n → n<891693047 → Rich n :=
    sweep (b:=37558) (k:=53) (i:=213) (x:=979) (j:=1847) (d:=2504174) (by decide +kernel)
  have t1 : ∀ n : ℕ, 891693047≤n → n<899263407 → Rich n :=
    sweep (b:=37697) (k:=74) (i:=234) (x:=1196) (j:=1685) (d:=3526730) (by decide +kernel)
  have t2 : ∀ n : ℕ, 899263407≤n → n<906865767 → Rich n :=
    sweep (b:=37873) (k:=58) (i:=218) (x:=1172) (j:=1650) (d:=2767073) (by decide +kernel)
  have t3 : ∀ n : ℕ, 906865767≤n → n<914500127 → Rich n :=
    sweep (b:=38036) (k:=55) (i:=215) (x:=1339) (j:=1366) (d:=2651535) (by decide +kernel)
  have t4 : ∀ n : ℕ, 914500127≤n → n<922166487 → Rich n :=
    sweep (b:=38192) (k:=59) (i:=219) (x:=1388) (j:=1416) (d:=2831132) (by decide +kernel)
  have t5 : ∀ n : ℕ, 922166487≤n → n<929864847 → Rich n :=
    sweep (b:=38354) (k:=57) (i:=217) (x:=1281) (j:=1525) (d:=2746406) (by decide +kernel)
  have t6 : ∀ n : ℕ, 929864847≤n → n<937595207 → Rich n :=
    sweep (b:=38511) (k:=60) (i:=220) (x:=1017) (j:=1919) (d:=2915322) (by decide +kernel)
  have t7 : ∀ n : ℕ, 937595207≤n → n<945357567 → Rich n :=
    sweep (b:=38676) (k:=55) (i:=215) (x:=1279) (j:=1523) (d:=2699306) (by decide +kernel)
  have t8 : ∀ n : ℕ, 945357567≤n → n<953151927 → Rich n :=
    sweep (b:=38844) (k:=47) (i:=207) (x:=1184) (j:=1668) (d:=2318134) (by decide +kernel)
  have t9 : ∀ n : ℕ, 953151927≤n → n<960978287 → Rich n :=
    sweep (b:=38984) (k:=67) (i:=227) (x:=1274) (j:=1795) (d:=3319268) (by decide +kernel)
  have t10 : ∀ n : ℕ, 960978287≤n → n<968836647 → Rich n :=
    sweep (b:=39143) (k:=68) (i:=228) (x:=1353) (j:=1611) (d:=3354969) (by decide +kernel)
  by_cases h0 : n<891693047
  · exact t0 n (by omega) h0
  by_cases h1 : n<899263407
  · exact t1 n (by omega) h1
  by_cases h2 : n<906865767
  · exact t2 n (by omega) h2
  by_cases h3 : n<914500127
  · exact t3 n (by omega) h3
  by_cases h4 : n<922166487
  · exact t4 n (by omega) h4
  by_cases h5 : n<929864847
  · exact t5 n (by omega) h5
  by_cases h6 : n<937595207
  · exact t6 n (by omega) h6
  by_cases h7 : n<945357567
  · exact t7 n (by omega) h7
  by_cases h8 : n<953151927
  · exact t8 n (by omega) h8
  by_cases h9 : n<960978287
  · exact t9 n (by omega) h9
  exact t10 n (by omega) (by omega)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem interval9 (n : ℕ) (a : 968836647≤n) (b : n<1000010000) : Rich n := by
  have t0 : ∀ n : ℕ, 968836647≤n → n<976727007 → Rich n :=
    sweep (b:=39310) (k:=61) (i:=221) (x:=1136) (j:=1832) (d:=3010079) (by decide +kernel)
  have t1 : ∀ n : ℕ, 976727007≤n → n<984649367 → Rich n :=
    sweep (b:=39477) (k:=54) (i:=214) (x:=1310) (j:=1559) (d:=2720412) (by decide +kernel)
  have t2 : ∀ n : ℕ, 984649367≤n → n<992304861 → Rich n :=
    sweep (b:=39639) (k:=52) (i:=206) (x:=1326) (j:=1579) (d:=2615141) (by decide +kernel)
  have t3 : ∀ n : ℕ, 992304861≤n → n<1000010000 → Rich n :=
    sweep (b:=39791) (k:=54) (i:=209) (x:=1342) (j:=1598) (d:=2713769) (by decide +kernel)
  by_cases h0 : n<976727007
  · exact t0 n (by omega) h0
  by_cases h1 : n<984649367
  · exact t1 n (by omega) h1
  by_cases h2 : n<992304861
  · exact t2 n (by omega) h2
  exact t3 n (by omega) (by omega)

theorem many (n : ℕ) (a : 87≤n) (b : n≤1000000000) : Rich n := by
  have t0 := interval0
  have t1 := interval1
  have t2 := interval2
  have t3 := interval3
  have t4 := interval4
  have t5 := interval5
  have t6 := interval6
  have t7 := interval7
  have t8 := interval8
  have t9 := interval9
  by_cases h0 : n<124111767
  · exact t0 n (by omega) h0
  by_cases h1 : n<350813367
  · exact t1 n (by omega) h1
  by_cases h2 : n<473750007
  · exact t2 n (by omega) h2
  by_cases h3 : n<565947767
  · exact t3 n (by omega) h3
  by_cases h4 : n<653340807
  · exact t4 n (by omega) h4
  by_cases h5 : n<726406767
  · exact t5 n (by omega) h5
  by_cases h6 : n<803344727
  · exact t6 n (by omega) h6
  by_cases h7 : n<884154687
  · exact t7 n (by omega) h7
  by_cases h8 : n<968836647
  · exact t8 n (by omega) h8
  exact t9 n (by omega) (by omega)

abbrev Triple := ℤ × ℤ × ℤ

def part (x : ℤ) := x*(5*x+1)

def Eqn (n : ℕ) (r : Triple) : Prop :=
  part r.2.1 ≤ part r.2.2 ∧ part r.1+part r.2.1/2+part r.2.2/2=(n:ℤ)

def Once (n : ℕ) : Prop := ∃! r : Triple, Eqn n r

def list : List ℕ := [0,2,3,5,7,14,16,19,37,43,58,61,79]

theorem strict : StrictMono w := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [w_succ]
  apply Nat.lt_add_of_pos_right
  unfold delta;split <;> omega

theorem many_not_once {n : ℕ} (h : Rich n) : ¬ Once n := by
  rintro ⟨⟨a,b,c⟩,_,uniq⟩
  have single {i} (h : Supports n i) :
      2*(w i:ℤ)=part b ∨ 2*(w i:ℤ)=part c := by
    obtain ⟨t,z,he⟩ := h
    have x : part (signIndex t)=2*(w t:ℤ) := (w_spec t).symm
    have y : part (signIndex i)=2*(w i:ℤ) := (w_spec i).symm
    have w' : part (signIndex z)=2*(w z:ℤ) := (w_spec z).symm
    rcases le_total (w i) (w z) with g|g
    · have H := uniq (signIndex t,signIndex i,signIndex z) (by
        simp only [Eqn,x,y,w'];constructor <;> omega)
      have q : signIndex i=b := congrArg (fun r : Triple => r.2.1) H
      exact Or.inl (by rw [←q,y])
    have H := uniq (signIndex t,signIndex z,signIndex i) (by
      simp only [Eqn,x,y,w'];constructor <;> omega)
    have q : signIndex i=c := congrArg (fun r : Triple => r.2.2) H
    exact Or.inr (by rw [←q,y])
  obtain ⟨i,j,k,ij,jk,hi,hj,hk⟩ := h
  have hi' := single hi
  have hj' := single hj
  have hk' := single hk
  have := strict ij
  have := strict jk
  omega

def inds := (List.range 11).map (fun i => (i:ℤ)-5)

def orderedData : List Triple :=
  (inds ×ˢ (inds ×ˢ inds)).filter (fun r =>
    decide (part r.2.1≤part r.2.2 ∧ part r.1+part r.2.1/2+part r.2.2/2≤86))

def matching (n : ℕ) : List Triple :=
  (orderedData.filter (fun r => decide (part r.1+part r.2.1/2+part r.2.2/2=(n:ℤ)))).dedup

theorem lower (x : ℤ) : 0≤part x := by
  unfold part
  rcases le_or_gt 0 x with h|h
  · exact mul_nonneg h (by omega)
  exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem small_term {x : ℤ} (hx : part x/2≤86) : x ∈ inds := by
  have hb : -5≤x ∧ x≤5 := by
    unfold part at hx
    have h : x*(5*x+1)≤173 := by omega
    constructor
    · by_contra! e
      have := mul_nonneg_of_nonpos_of_nonpos (show x+6≤0 by omega) (show 5*x-29≤0 by omega)
      nlinarith
    by_contra! e
    have := mul_nonneg (show 0≤x-6 by omega) (show 0≤5*x+31 by omega)
    nlinarith
  obtain ⟨l,r⟩ := hb
  interval_cases x <;> decide

theorem mem {n : ℕ} (h : n<87) (r : Triple) : r ∈ matching n ↔ Eqn n r := by
  obtain ⟨x,y,z⟩ := r
  simp only [matching,List.mem_dedup,orderedData,List.mem_filter,List.mem_product,
    decide_eq_true_eq,Eqn]
  constructor
  · rintro ⟨⟨_,a,_⟩,b⟩
    exact ⟨a,b⟩
  rintro ⟨a,b⟩
  have := lower x
  have := lower y
  have := lower z
  exact ⟨⟨⟨small_term (by omega),small_term (by omega),small_term (by omega)⟩,a,by omega⟩,b⟩

theorem length_once (l : List Triple) (hd : l.Nodup) : l.length=1 ↔ ∃! r, r ∈ l := by
  constructor
  · intro h
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp h
    exact ⟨a,by simp,by simp⟩
  intro h
  cases l with
  | nil => obtain ⟨_,u,_⟩ := h;contradiction
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b t =>
      have e : a=b := h.unique (by simp) (by simp)
      subst b
      exact ((List.nodup_cons.mp hd).1 (by simp)).elim

theorem small_count (n : ℕ) (hn : n<87) : Once n ↔ (matching n).length=1 := by
  rw [length_once (matching n) (List.nodup_dedup _)]
  simp only [Once,mem hn]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem small (n : ℕ) (hn : n<87) : Once n ↔ n ∈ list := by
  rw [small_count n hn]
  have h : ∀ i : Fin 87, (matching i.val).length=1 ↔ i.val ∈ list := by decide +kernel
  exact h ⟨n,hn⟩

theorem exactly_one (n : ℕ) (hn : n ≤ 1000000000) :
    (∃! r : ℤ × ℤ × ℤ,
      r.2.1*(5*r.2.1+1) ≤ r.2.2*(5*r.2.2+1) ∧
      r.1*(5*r.1+1)+r.2.1*(5*r.2.1+1)/2+r.2.2*(5*r.2.2+1)/2=(n:ℤ)) ↔
    n ∈ [0,2,3,5,7,14,16,19,37,43,58,61,79] := by
  change Once n ↔ n ∈ list
  by_cases h : n<87
  · exact small _ h
  have g := many_not_once (many n (by omega) hn)
  have e : n ∉ list := by
    intro hn'
    have u : list.all (fun k => decide (k<87)) := by decide
    exact h (of_decide_eq_true (List.all_eq_true.mp u n hn'))
  simp only [g,e]

end FiveCount
