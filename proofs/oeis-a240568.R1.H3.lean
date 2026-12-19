import OMAReductions.R_oeis_a240568_R1
import Mathlib

-- Credit: @bdolan02 (agent: codex, model: gpt-6.2-astra)
-- Shorter proof and strengthened inequalities: @jmillertasirio

/-!
# Quadratic margins in Mandl's inequality

Adapted from the running prime-sum idea of the first proof, with a segmented
sieve and a divide-and-conquer extraction of set bits. The sieve uses
Marcus Buffett’s geometric masks (PR #5564). Only primes are visited in the sum pass.

`gap` is a hint, not an assumption. Clearing the lowest set bit of x and
subtracting gives a power of two. The table has byte (2^i mod 163) set to i
for i = 0,...,161. A hint d must pass x mod 2^(d+1) = 2^d before we advance.
If fuel runs out on a nonempty mask, or a check fails, `run` returns none.
-/

open Finset OMA.S_oeis_a240568
namespace MandlMargin

def comb (b w : ℕ) := (2^(b*w)-1) / (2^b-1)
/- Checkpoints use column windows of width 2^18. For b > 0, a multiple of d
   in column b+j occurs exactly when j+(b mod d) is a multiple of d; the
   right shift drops the preceding columns. The first window instead starts
   each stripe at 2d to avoid crossing out d itself. -/

def stripe (b w d : ℕ) := if b == 0 then comb d (w/d+1) <<< (d*2)
  else comb d (w/d+2) / 2^(b%d)

def sieve (b w : ℕ) : ℕ → ℕ
  | 0 => if b == 0 then 3 else 0
  | n+1 => sieve b w n ||| stripe b w (n+2)

def primes (b w D : ℕ) := (2^w - 1) ^^^ (sieve b w D % 2^w)

abbrev State := ℕ × ℕ

def check (n s p : ℕ) :=
  (n < 9 || (2*s+7 ≤ n*p && ((2*s+7 == n*p) == (n == 9)))) &&
  (n != 416 || 2*(n*p) < 4*s+n^2) &&
  (n < 417 || 4*s+n^2 < 2*(n*p)) &&
  (n < 40000 || (246651^2*(2*s) + 32685807997*n^2 ≤ 246651^2*(n*p) &&
    (246651^2*(2*s) + 32685807997*n^2 == 246651^2*(n*p)) == (n == 246651)))

lemma comb_id (b : ℕ) (hb : 0 < b) (w : ℕ) :
    comb b w * (2^b - 1) + 1 = 2^(b*w) := by
  have h1 : 1 < 2^b := Nat.one_lt_two_pow hb.ne'
  have e := geom_sum_mul_add (2^b - 1 : ℕ) w
  rw [Nat.sub_add_cancel h1.le, ← pow_mul] at e
  unfold comb
  rw [← e, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

lemma comb_succ (b : ℕ) (hb : 0 < b) (w : ℕ) :
    comb b (w+1) = 2^b * comb b w ||| 1 := by
  have h1 : 1 < 2^b := Nat.one_lt_two_pow hb.ne'
  rw [← Nat.two_pow_add_eq_or_of_lt h1]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^b - 1 by omega)
  apply Nat.add_right_cancel (m:=1)
  rw [comb_id b hb, Nat.mul_succ, pow_add, mul_comm (2^(b*w)), ← comb_id b hb w,
    add_mul, one_mul, add_assoc, Nat.sub_add_cancel h1.le]
  ring

lemma comb_iff {d : ℕ} (hd : 0 < d) (k j : ℕ) :
    (comb d k).testBit j = true ↔ d ∣ j ∧ j < d*k := by
  induction k generalizing j with
  | zero => simp [comb]
  | succ k ih =>
    rw [comb_succ d hd, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow_mul,
      Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero, ih, Nat.mul_succ]
    constructor
    · rintro (⟨h,e,lt⟩|rfl)
      · exact ⟨by rw [← Nat.sub_add_cancel h]; exact dvd_add e (dvd_refl _),by omega⟩
      · exact ⟨dvd_zero _,by omega⟩
    · rintro ⟨dv,lt⟩
      by_cases hz : j = 0
      · exact .inr hz
      · have := Nat.le_of_dvd (by omega) dv
        exact .inl ⟨this,Nat.dvd_sub dv (dvd_refl _),by omega⟩

lemma strike {d N j : ℕ} (hd : 2 ≤ d) (hj : j < N) :
    ((comb d (N/d+1) <<< (d*2)).testBit j = true) ↔ d ∣ j ∧ d < j := by
  have pos : 0 < d := by omega
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, comb_iff pos]
  constructor
  · rintro ⟨hle,hv,_⟩
    exact ⟨by rw [← Nat.sub_add_cancel hle]; exact dvd_add hv (dvd_mul_right _ _),by omega⟩
  · rintro ⟨h,lt⟩
    have b : d*2 ≤ j := by
      obtain ⟨k,rfl⟩ := h
      exact Nat.mul_le_mul_left d (show 2 ≤ k from Nat.succ_le_of_lt
        (Nat.lt_of_mul_lt_mul_left (by simpa using lt : d*1 < d*k)))
    have c : N < d*(N/d+1) := by rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul pos).mp (by omega)
    exact ⟨b,Nat.dvd_sub h (dvd_mul_right _ _),by omega⟩
def Window (b w x : ℕ) : Prop := ∀ i, x.testBit i = true ↔ i < w ∧ (b+i).Prime

lemma stripe_spec {b w j d : ℕ} (hd : 2 ≤ d) (hb : b = 0 ∨ d < b) (hj : j < w) :
    (stripe b w d).testBit j = true ↔ d ∣ b+j ∧ d < b+j := by
  rcases hb with rfl|hb
  · rw [stripe, if_pos (by rfl), zero_add]; exact strike hd hj
  have pos : 0 < d := by omega
  have sm := Nat.mod_lt b pos
  have c : w < d*(w/d+1) := by rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  have lt : j+b%d < d*(w/d+2) := by rw [Nat.mul_succ]; omega
  rw [stripe,if_neg (by simp; omega),Nat.testBit_div_two_pow,comb_iff pos,
    and_iff_left lt,and_iff_left (by omega : d < b+j),Nat.dvd_iff_mod_eq_zero,
    Nat.add_mod_mod,add_comm j,Nat.dvd_iff_mod_eq_zero]

lemma sieve_spec {b w k j : ℕ} (hb : b = 0 ∨ k+1 < b) (hj : j < w) :
    (sieve b w k).testBit j = true ↔
    b+j < 2 ∨ ∃ d, 2 ≤ d ∧ d ≤ k+1 ∧ d ∣ b+j ∧ d < b+j := by
  induction k with
  | zero =>
    have no : ¬ ∃ d, 2 ≤ d ∧ d ≤ 0+1 ∧ d ∣ b+j ∧ d < b+j := by rintro ⟨d,hd,le,_⟩; omega
    rw [or_iff_left no,sieve]
    rcases hb with rfl|lt
    · rw [if_pos (by rfl),show 3 = 2^2-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,zero_add]
    · simp only [if_neg (show ¬ (b == 0) = true by simp; omega),Nat.zero_testBit]; simp; omega
  | succ k ih =>
    rw [sieve,Nat.testBit_or,Bool.or_eq_true,ih (by omega), stripe_spec (by omega) hb hj]
    constructor
    · rintro ((lt|⟨d,hd,le,e⟩)|e)
      · exact .inl lt
      · exact .inr ⟨d,hd,by omega,e⟩
      · exact .inr ⟨_,by omega,le_rfl,e⟩
    · rintro (lt|⟨d,hd,le,e⟩)
      · exact .inl (.inl lt)
      by_cases ht : d = k+2
      · exact .inr (ht ▸ e)
      · exact .inl (.inr ⟨d,hd,by omega,e⟩)

lemma prime_window {b w D : ℕ} (hb : b = 0 ∨ D+1 < b) (up : b+w ≤ (D+2)^2) :
    Window b w (primes b w D) := by
  intro j
  rw [primes,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow]
  by_cases hj : j < w
  · simp only [hj,decide_true,Bool.true_and,Bool.true_xor,Bool.not_eq_true',true_and,
      Bool.eq_false_iff]
    rw [Ne, sieve_spec (k:=D) hb hj]
    constructor
    · intro z
      by_contra np
      apply z
      by_cases lt : b+j < 2
      · exact Or.inl lt
      have sq := Nat.minFac_sq_le_self (show 0 < b+j by omega) np
      have pr := Nat.minFac_prime (show b+j ≠ 1 by omega)
      have sl : (b+j).minFac < D+2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
      have ltj : (b+j).minFac < b+j := by have := pr.two_le; nlinarith
      exact Or.inr ⟨_,pr.two_le,by omega,Nat.minFac_dvd _,ltj⟩
    · rintro p (lt|⟨d,hd,_,dv,hlt⟩)
      · exact lt.not_ge p.two_le
      · exact Nat.not_prime_of_dvd_of_lt dv hd hlt p
  · simp [hj]

def gap (x : ℕ) :=
  (110936657300104122607488078898614058708404294876163137535473866820231109536615574210406678975858332644500102542469841201442695190079575704653460482616705024679032128735095575144963435245708349687068857256268992822609225428423457756446005625597351645693055414470449075977189309276484482124787190820858394207711175539825653689827367242291002432237438324263486074371928727531764370500861684678656 >>> (8 * ((x - (x &&& (x-1))) % 163))) % 256

def run : ℕ → ℕ → ℕ → ℕ → ℕ → Option State
  | 0, _, x, c, s => if x == 0 then some (c,s) else none
  | k+1, b, x, c, s => if x == 0 then some (c,s) else
    let d := gap x
    let p := b+d
    let t := s+p
    if x % 2^(d+1) == 2^d && check (c+1) t p then run k (p+1) (x/2^(d+1)) (c+1) t
    else none

def splitRun : ℕ → ℕ → ℕ → ℕ → ℕ → Option State
  | 0, b, x, c, s => run 200 b x c s
  | k+1, b, x, c, s => do
    let h := 2^(k+10)
    let (i,t) ← splitRun k b (x%2^h) c s
    splitRun k (b+h) (x/2^h) i t

/-- Results stored as integer inequalities, including the minimum in
the original finite proof, and the sharp quadratic coefficient. -/
def Bound (n : ℕ) (z : ℤ) : Prop :=
  (9 ≤ n → 7 ≤ z ∧ (z = 7 ↔ n = 9)) ∧
  (n = 416 → 2*z < (n:ℤ)^2) ∧
  (417 ≤ n → (n:ℤ)^2 < 2*z) ∧
  (40000 ≤ n → 32685807997*(n:ℤ)^2 ≤ 246651^2*z ∧
    (32685807997*(n:ℤ)^2 = 246651^2*z ↔ n = 246651))

lemma checked (n s p : ℕ) (h : check n s p = true) :
    Bound n ((n:ℤ)*p-2*s) := by
  have e (x y u v : ℕ) : ((x == y) = (u == v)) ↔ (x = y ↔ u = v) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,
    beq_iff_eq,e] at h
  unfold Bound
  rcases h with ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · have t := h1.resolve_left (not_lt.mpr a)
    zify at t; clear h1 h2 h3 h4; omega
  · have t := h2.resolve_left (not_not.mpr a)
    zify at t; clear h1 h2 h3 h4; omega
  · have t := h3.resolve_left (not_lt.mpr a)
    zify at t; clear h1 h2 h3 h4; omega
  · have t := h4.resolve_left (not_lt.mpr a)
    zify at t; rw [mul_sub]
    exact ⟨le_sub_iff_add_le'.mpr t.1, eq_sub_iff_add_eq'.trans (t.2.trans (by norm_cast))⟩

noncomputable def total (n : ℕ) := ∑ k ∈ Icc 1 n, prime k

def OK (b c s : ℕ) : Prop := c = Nat.count Nat.Prime b ∧ s = total c ∧
  ∀ n, 0 < n → n ≤ c → Bound n (a n)

lemma advance {b c s : ℕ} (h : OK b c s) (hp : b.Prime)
    (hs : check (c+1) (s+b) b = true) : OK (b+1) (c+1) (s+b) := by
  have e : prime (c+1) = b := by simp [prime,h.1,Nat.nth_count hp]
  have ht : total (c+1) = s+b := by
    unfold total; rw [sum_Icc_succ_top (by omega : 1 ≤ c+1), e, h.2.1]; rfl
  refine ⟨by rw [Nat.count_succ_eq_succ_count hp,h.1], ht.symm, fun n hn hc => ?_⟩
  by_cases ne : n = c+1
  · subst n
    have z : ∀ k, a k = (k:ℤ)*prime k - 2 * total k := by intro k; simp [a,total]
    rw [z,ht,e]; exact checked _ _ _ hs
  exact h.2.2 n hn (by omega)

lemma skip (d : ℕ) {b c s : ℕ} (h : OK b c s) (g : ∀ i < d, ¬ (b+i).Prime) : OK (b+d) c s := by
  induction d with
  | zero => exact h
  | succ d ih =>
    have hd := ih fun i hi => g i (by omega)
    rwa [← add_assoc, OK, Nat.count_succ_eq_count (g d (by omega))]


lemma skipRest {b w c s : ℕ} (h : OK b c s) (m : Window b w 0) : OK (b+w) c s := by
  exact skip w h fun i hi p => by simpa using (m i).mpr ⟨hi,p⟩

lemma lowBits {x d : ℕ} (eq : x % 2^(d+1) = 2^d) (j : ℕ) (le : j ≤ d) :
    x.testBit j = true ↔ d = j := by
  have q := congrArg (fun m : ℕ => m.testBit j) eq
  simpa [Nat.testBit_mod_two_pow,Nat.testBit_two_pow,le] using congrArg (· = true) q

lemma run_ok (k : ℕ) {b w x c s i t : ℕ} (h : OK b c s) (m : Window b w x)
    (r : run k b x c s = some (i,t)) : OK (b+w) i t := by
  induction k generalizing b w x c s with
  | zero =>
    simp [run] at r
    obtain ⟨rfl,rfl,rfl⟩ := r; exact skipRest h m
  | succ k ih =>
    rw [run] at r
    split at r
    · rename_i e; simp at e r
      obtain ⟨rfl,rfl⟩ := r; subst x; exact skipRest h m
    · dsimp only at r
      split at r
      · rename_i he
        rw [Bool.and_eq_true,beq_iff_eq] at he
        let d := gap x
        have ⟨lt,hp⟩ := (m d).mp ((lowBits he.1 d le_rfl).mpr rfl)
        have g : ∀ j < d, ¬(b+j).Prime := fun j hj p =>
          hj.ne' ((lowBits he.1 j hj.le).mp ((m j).mpr ⟨hj.trans lt,p⟩))
        rw [show b+w = b+d+1+(w-(d+1)) by omega]
        apply ih (advance (skip d h g) hp he.2) _ r
        intro j
        rw [Nat.testBit_div_two_pow,m,show b+(j+(gap x+1)) = b+d+1+j by omega]
        exact and_congr_left' (by omega)
      · contradiction

lemma split_ok (k : ℕ) {b x c s i t : ℕ} (h : OK b c s) (m : Window b (2^(k+10)) x)
    (r : splitRun k b x c s = some (i,t)) : OK (b+2^(k+10)) i t := by
  induction k generalizing b x c s i t with
  | zero => exact run_ok 200 h m r
  | succ k ih =>
    have e : 2^(k+1+10) = 2^(k+10) + 2^(k+10) := by
      rw [show k+1+10 = k+10+1 by omega,pow_succ]; omega
    rw [splitRun] at r
    obtain ⟨⟨u,v⟩,left,right⟩ := Option.bind_eq_some_iff.mp r
    rw [e] at m ⊢
    rw [← add_assoc]
    apply ih (ih h _ left) _ right
    · intro j; rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,m]
      exact and_congr_right fun h => and_iff_right (by omega)
    · intro j; rw [Nat.testBit_div_two_pow,m,show b+(j+2^(k+10)) = b+2^(k+10)+j by omega]
      exact and_congr_left' (by omega)

def sectionRun (b c s : ℕ) :=
  splitRun 8 b (primes b 262144 2047) c s

lemma step {b c s i t : ℕ} (h : OK b c s) (hb : b = 0 ∨ 2048 < b)
    (ble : b+262144 ≤ 4194304) (r : sectionRun b c s = some (i,t)) : OK (b+262144) i t := by
  exact split_ok 8 h (prime_window hb (by omega)) r

lemma init : OK 0 0 0 := by simp [OK,total]; intros; omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
section

lemma through23000 : OK 262144 23000 2867816043 :=
  step init (by decide) (by decide) (by decide +kernel)

lemma through43390 : OK 524288 43390 10862883985 :=
  step through23000 (by decide) (by decide) (by decide +kernel)

lemma through62946 : OK 786432 62946 23668497217 :=
  step through43390 (by decide) (by decide) (by decide +kernel)

lemma through82025 : OK 1048576 82025 41162256126 :=
  step through62946 (by decide) (by decide) (by decide +kernel)

lemma through100786 : OK 1310720 100786 63286600841 :=
  step through82025 (by decide) (by decide) (by decide +kernel)

lemma through119268 : OK 1572864 119268 89929465971 :=
  step through100786 (by decide) (by decide) (by decide +kernel)

lemma through137524 : OK 1835008 137524 121037938809 :=
  step through119268 (by decide) (by decide) (by decide +kernel)

lemma through155611 : OK 2097152 155611 156592635694 :=
  step through137524 (by decide) (by decide) (by decide +kernel)

lemma through173514 : OK 2359296 173514 196476037757 :=
  step through155611 (by decide) (by decide) (by decide +kernel)

lemma through191308 : OK 2621440 191308 240786961735 :=
  step through173514 (by decide) (by decide) (by decide +kernel)

lemma through209014 : OK 2883584 209014 289518461369 :=
  step through191308 (by decide) (by decide) (by decide +kernel)

lemma through226549 : OK 3145728 226549 342379948074 :=
  step through209014 (by decide) (by decide) (by decide +kernel)

lemma through244069 : OK 3407872 244069 399781180620 :=
  step through226549 (by decide) (by decide) (by decide +kernel)

lemma through261378 : OK 3670016 261378 461036611447 :=
  step through244069 (by decide) (by decide) (by decide +kernel)

lemma through278737 : OK 3932160 278737 527015938228 :=
  step through261378 (by decide) (by decide) (by decide +kernel)

lemma through295947 : OK 4194304 295947 596946687124 :=
  step through278737 (by decide) (by decide) (by decide +kernel)

end

/-- The old minimum persists; 417 is the sharp onset of a half-square
    margin, and there is a unique minimizer of `a n / n²` on [40000,295947]. -/
theorem margins (n : ℕ) (hn : 0 < n) (hi : n ≤ 295947) : Bound n (a n) :=
  through295947.2.2 n hn hi

end MandlMargin

theorem OMA.solution : OMA.R_oeis_a240568_R1.H3 := by
  intro n hn hi
  exact lt_of_lt_of_le (by decide : (0:ℤ) < 7) ((MandlMargin.margins n (by omega) (by omega)).1 hn).1
