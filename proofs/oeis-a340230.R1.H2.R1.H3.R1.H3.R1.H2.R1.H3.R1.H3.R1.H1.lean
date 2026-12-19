import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
# A340230: the interval [1673595, 1789515) for the small-prime part

It suffices to use three of the seven divisor counts. `walk` first enumerates
exponents at 3,...,23. The remaining cofactor has only large primes, so
its divisor count is at most eight. `row` checks a whole fibre over this
cofactor at once. Two gcd tests discard impossible counts, then `fits`
performs truncated trial division with a size cutoff at every step.
All prime tables, shortlists and interval checks are verified in Lean.

-/

-- Credit: @brantlymillegan (first proof); @jmillertasirio (shorter proof)

namespace Jump

def peel (p : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, n, f => (n,f)
  | k+1, n, f => if n % p = 0 then peel p k (n/p) (f+1) else (n,f)

def fits : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | p::ps, n, d =>
    if n < p ^ ((d-1).log2+1) then false
    else if n % p = 0 then
      let t := peel p 40 n 1
      d % t.2 == 0 &&
        (if d == t.2 then t.1 == 1 else if d/t.2 == 2 then true else fits ps t.1 (d/t.2))
    else fits ps n d

/- If all prime factors are ≥ a, then n ≥ a^Ω(n), whereas τ(n) ≤ 2^Ω(n).
   Thus a proposed divisor count gives a fast cut, without factoring n. -/
def Rough (a n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → a ≤ p

lemma capacity {n a : ℕ} (hn : 0 < n) (h : Rough a n) :
    ∃ k : ℕ, n.divisors.card ≤ 2^k ∧ a^k ≤ n := by
  refine ⟨∑ p ∈ n.primeFactors, n.factorization p, ?_, ?_⟩
  · rw [Nat.card_divisors hn.ne', ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun _ _ => Nat.lt_two_pow_self)
  · rw [← Finset.prod_pow_eq_pow_sum]
    refine le_trans ?_ (Nat.prod_primeFactors_pow_factorization hn.ne').symm.le
    exact Finset.prod_le_prod' fun p hp => Nat.pow_le_pow_left (h p
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)) _

lemma enough {n a d : ℕ} (hn : 0 < n) (ha : 0 < a) (h : Rough a n)
    (hd : 2 ≤ d) (he : n.divisors.card = d) : a ^ ((d-1).log2+1) ≤ n := by
  obtain ⟨k, hc, hk⟩ := capacity hn h
  rw [he] at hc
  have hx : (d-1).log2 < k := (Nat.log2_lt (by omega)).mpr (by omega)
  exact (Nat.pow_le_pow_right ha hx).trans hk

lemma split {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    n.divisors.card = (n.factorization p + 1)*(n / p ^ n.factorization p).divisors.card := by
  have eq := ((Nat.coprime_ordCompl hp hn.ne').pow_left (n.factorization p)).card_divisors_mul
  rw [Nat.ordProj_mul_ordCompl_eq_self, Nat.divisors_prime_pow hp, Finset.card_map,
    Finset.card_range] at eq
  exact eq

lemma peel_spec {p n k : ℕ} (hp : p.Prime) (hn : 0 < n) (hk : n < 2^k) (f : ℕ) :
    peel p k n f = (n / p ^ n.factorization p, n.factorization p + f) := by
  induction k generalizing n f with
  | zero => rw [pow_zero] at hk; omega
  | succ k ih =>
    rw [peel]
    split_ifs with h
    · have dvd := Nat.dvd_of_mod_eq_zero h
      have lt : n / p < 2 ^ k := (Nat.div_lt_iff_lt_mul hp.pos).mpr
        (hk.trans_le (by rw [pow_succ]; exact Nat.mul_le_mul_left _ hp.two_le))
      have pos : 0 < n/p := Nat.div_pos (Nat.le_of_dvd hn dvd) hp.pos
      have e : n.factorization p = (n/p).factorization p + 1 := by
        have eq := Nat.factorization_mul pos.ne' hp.ne_zero
        rw [Nat.div_mul_cancel dvd] at eq
        rw [eq,Finsupp.add_apply,hp.factorization_self]
      rw [ih pos lt, e, pow_succ', Nat.div_div_eq_div_mul]
      congr 1; omega
    · rw [Nat.factorization_eq_zero_of_not_dvd (mt Nat.mod_eq_zero_of_dvd h)]
      simp

/- The list need only contain the prime factors below a cutoff. We may
   stop early and return true, but must never reject the right count. -/
def Chart (b : ℕ) (l : List ℕ) : Prop :=
  l.Pairwise (· < ·) ∧ ∀ p ∈ l, Nat.Prime p ∧ p < b

def Covered (b n : ℕ) (l : List ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p < b → p ∈ l

lemma fits_ok {b n d : ℕ} {l : List ℕ} (chart : Chart b l) (inc : Covered b n l)
    (hn : 0 < n) (hb : n < 2^40) (hd : 2 ≤ d) (he : n.divisors.card = d) :
    fits l n d = true := by
  induction l generalizing n d with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨hs, hg⟩ := chart
    obtain ⟨hp, pb⟩ := hg p List.mem_cons_self
    obtain ⟨hmin,hs⟩ := List.pairwise_cons.mp hs
    have ch : Chart b l := ⟨hs,fun a ha => hg a (List.mem_cons_of_mem _ ha)⟩
    have rough : Rough p n := by
      intro a ha hna
      by_contra! h
      rcases List.mem_cons.mp (inc a ha hna (h.trans pb)) with e|e
      · omega
      · exact (hmin a e).not_ge h.le
    have next {m : ℕ} (hm : m ∣ n) (np : ¬p ∣ m) : Covered b m l := by
      intro a ha ham hlt
      exact (List.mem_cons.mp (inc a ha (ham.trans hm) hlt)).resolve_left
        (by rintro rfl; contradiction)
    rw [fits,if_neg (not_lt.mpr (enough hn hp.pos rough hd he))]
    split_ifs with h
    · rw [peel_spec hp hn hb]
      dsimp only
      let m := n / p ^ n.factorization p
      let f := n.factorization p + 1
      have fpos : 0 < f := Nat.succ_pos _
      have eq : d = f*m.divisors.card := he.symm.trans (split hn hp)
      have dd : d / f = m.divisors.card := by rw [eq,Nat.mul_div_cancel_left _ fpos]
      rw [Bool.and_eq_true]
      refine ⟨beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd ⟨_,eq⟩), ?_⟩
      have pos : 0 < m.divisors.card := Nat.pos_of_mul_pos_left (eq ▸ (show 0 < d by omega))
      split_ifs with a c
      · have e : d = f := beq_iff_eq.mp a
        have one : m.divisors.card = 1 := by rw [← dd,e,Nat.div_self fpos]
        exact beq_iff_eq.mpr ((Nat.divisors_card_eq_one_iff m).mp one)
      · rfl
      · have nf : d ≠ f := by simpa [f] using a
        have no : m.divisors.card ≠ 1 := fun e => nf (by rw [eq,e,mul_one])
        exact ih ch (next (Nat.ordCompl_dvd n p) (Nat.not_dvd_ordCompl hp hn.ne'))
          (Nat.ordCompl_pos _ hn.ne') ((Nat.ordCompl_le n p).trans_lt hb)
          (show 2 ≤ d/f by omega) dd.symm
    · exact ih ch (next (dvd_refl n) (mt Nat.mod_eq_zero_of_dvd h)) hn hb hd he

/- Trial division for numbers strictly below 32². -/
def trial (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => ((k+2)^2 > n || n % (k+2) != 0) && trial n k

lemma trial_iff (n k : ℕ) : trial n k = true ↔
    ∀ m : ℕ, 2 ≤ m → m ≤ k+1 → m*m ≤ n → ¬ m ∣ n := by
  induction k with
  | zero => rw [trial]; exact iff_of_true rfl (by intros; omega)
  | succ k ih =>
    rw [trial, Bool.and_eq_true, ih, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, pow_two]
    constructor
    · rintro ⟨h,g⟩ m hm hmax h2
      by_cases e : m=k+2
      · subst m; exact mt Nat.mod_eq_zero_of_dvd (h.resolve_left (not_lt.mpr h2))
      · exact g m hm (by omega) h2
    · intro h
      exact ⟨or_iff_not_imp_left.mpr fun le e => h (k+2) (by omega) le_rfl (not_lt.mp le)
        (Nat.dvd_of_mod_eq_zero e),fun m hm hmax => h m hm (by omega)⟩

def isP (n : ℕ) := decide (2 ≤ n) && trial n 30

lemma isP_iff (n : ℕ) (hn : n < 1024) : isP n = true ↔ n.Prime := by
  have h : n.sqrt < 32 := Nat.sqrt_lt.mpr hn
  rw [isP, Bool.and_eq_true, decide_eq_true_eq, trial_iff, Nat.prime_def_le_sqrt]
  exact and_congr_right fun _ => ⟨fun a m hm hsq => a m hm (by omega) (Nat.le_sqrt.mp hsq),
    fun a m hm _ hsq => a m hm (Nat.le_sqrt.mpr hsq)⟩

lemma table {a b n : ℕ} {l : List ℕ} (hb : b ≤ 1024)
    (e : (List.range b).filter (fun p => (decide (a ≤ p) && isP p)) = l)
    (r : Rough a n) : Chart b l ∧ Covered b n l := by
  subst l
  refine ⟨⟨List.pairwise_lt_range.filter _, fun p hp => ?_⟩, ?_⟩
  · obtain ⟨hx,hy⟩ := List.mem_filter.mp hp
    rw [Bool.and_eq_true] at hy
    exact ⟨(isP_iff _ ((List.mem_range.mp hx).trans_le hb)).mp hy.2, List.mem_range.mp hx⟩
  · exact fun p hp hd hlt => List.mem_filter.mpr
      ⟨List.mem_range.mpr hlt, Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true (r p hp hd), (isP_iff _ (hlt.trans_le hb)).mpr hp⟩⟩

def small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997]

def big : List ℕ := [29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389]

def bases4 : List ℕ := [1673595,1726725,1740375,1756755,1777545,1786785]
def bases6 : List ℕ := [1687257,1716099,1731807,1760535]
def bases8 : List ℕ := [1675401,1680705,1697025,1699677,1753125,1753635,1759875,1760913,1784133,1785375]

def avoid (r s : ℕ) : Bool :=
  !(s*r ≤ 213536830507 && fits small (s*r-2) 96 && fits small (s*r-4) 24)

def gate4 : ℕ := 7708090829879083242253957144921498475431221248333676286645875796292018006844246582528521200518670937399274830352151394291233540073280973779315653
def gate6 : ℕ := 2756205443

def row (r : ℕ) : Bool :=
  !(r.gcd 223092870 == 1) ||
  r.gcd gate4 == 1 ||
  (bases4.all (avoid r) &&
   (r.gcd gate6 == 1 ||
   ((!fits big r 6 || bases6.all (avoid r)) &&
   (!fits big r 8 || bases8.all (avoid r)))))

def run : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, r => row r && run k (r+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma checkSmall : (List.range 1000).filter (fun p => (decide (5 ≤ p) && isP p)) = small := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma checkBig : (List.range 397).filter (fun p => (decide (29 ≤ p) && isP p)) = big := by
  decide +kernel

lemma gate {r d g t : ℕ} (hr : 0 < r) (h : Rough 29 r)
    (ht : (List.range t).all (fun p => decide (isP p = true → 29 ≤ p → p ∣ g)) = true)
    (hd : 2 ≤ d) (he : r.divisors.card = d) (hle : r < t^((d-1).log2+1))
    (tp : 0 < t) (tb : t ≤ 1024) : r.gcd g ≠ 1 := by
  intro cop
  suffices ht' : Rough t r from hle.not_ge (enough hr tp ht' hd he)
  intro p hp hdv
  by_contra! hlt
  have div := of_decide_eq_true (List.all_eq_true.mp ht p (List.mem_range.mpr hlt))
    ((isP_iff _ (hlt.trans_le tb)).mpr hp) (h p hp hdv)
  have u := Nat.dvd_gcd hdv div
  rw [cop] at u
  exact hp.ne_one (Nat.eq_one_of_dvd_one u)

set_option maxRecDepth 4096 in
lemma check4 : (List.range 383).all (fun p => decide (isP p = true → 29 ≤ p → p ∣ gate4)) = true := by
  decide +kernel

lemma check6 : (List.range 53).all (fun p => decide (isP p = true → 29 ≤ p → p ∣ gate6)) = true := by
  decide +kernel

def lower : ℕ := 1673595
def upper : ℕ := 1789515
def primes : List ℕ := [3,5,7,11,13,17,19,23]

def part (l : List ℕ) (n : ℕ) := (l.map (fun p => p ^ n.factorization p)).prod

def member (s d : ℕ) : Bool :=
  (d == 4 && bases4.contains s) || (d == 6 && bases6.contains s) ||
  (d == 8 && bases8.contains s)

/- Visit exponents e = 0,1,... while p^e still fits, only descending
   into the next prime when e+1 divides the residual divisor count. -/
def visit (p d : ℕ) (go : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, s, f => decide (upper ≤ s) ||
      ((d % f != 0 || go s (d/f)) && visit p d go k (s*p) (f+1))

def walk : List ℕ → ℕ → ℕ → Bool
  | [], s, d => decide (s < lower) || s % 3 != 0 || decide (8 < d) || member s d
  | p::ps, s, d => visit p d (walk ps) 24 s 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma checked : walk primes 1 384 = true := by decide +kernel

lemma visit_ok {go : ℕ → ℕ → Bool} {p d e k s f : ℕ}
    (hp : 0 < p) (hk : e < k) (hs : s*p^e < upper)
    (hd : e+f ∣ d) (h : visit p d go k s f = true) : go (s*p^e) (d/(e+f)) = true := by
  induction k generalizing e s f with
  | zero => omega
  | succ k ih =>
    have lt := (Nat.le_mul_of_pos_right s (pow_pos hp e)).trans_lt hs
    rw [visit, Bool.or_eq_true, decide_eq_true_eq] at h
    replace h := h.resolve_left lt.not_ge
    rw [Bool.and_eq_true] at h
    cases e with
    | zero =>
      rw [zero_add] at hd
      simpa [Nat.mod_eq_zero_of_dvd hd] using h.1
    | succ e =>
      rw [pow_succ',← mul_assoc] at hs ⊢
      rw [Nat.succ_add, ← Nat.add_succ] at hd ⊢
      exact ih (by omega) hs hd h.2

lemma walk_ok {l : List ℕ} {n s x : ℕ} (ch : Chart 29 l) (inc : Covered 29 n l)
    (hn : 0 < n) (sp : 0 < s) (hx : s * part l n = x)
    (lo : lower ≤ x) (hi : x < upper) (div : 3 ∣ x)
    (bound : s*n ≤ 213536830507) (h : walk l s n.divisors.card = true) :
    ∃ r : ℕ, 0 < r ∧ r ≤ 146066 ∧ Rough 29 r ∧ x*r = s*n ∧ member x r.divisors.card = true := by
  induction l generalizing n s with
  | nil =>
    simp [part] at hx
    subst s
    have rough : Rough 29 n := by
      intro a ha hd
      exact le_of_not_gt fun e => List.not_mem_nil (inc a ha hd e)
    have hle : n ≤ 146066 := by
      have := (Nat.mul_le_mul_right n lo).trans bound
      have hlow : 1461915 ≤ lower := by decide
      have := (Nat.mul_le_mul_right n hlow).trans this
      omega
    obtain ⟨k, hk, hb⟩ := capacity hn rough
    have klt : k < 4 := by
      by_contra! g
      have := (Nat.pow_le_pow_right (show 0 < 29 by decide) g).trans hb
      norm_num at this; omega
    have cap := hk.trans (Nat.pow_le_pow_right (show 0 < 2 by decide) (show k ≤ 3 by omega))
    refine ⟨n,hn,hle,rough,rfl,?_⟩
    simpa [walk, Nat.not_lt.mpr lo, Nat.mod_eq_zero_of_dvd div, Nat.not_lt.mpr cap] using h
  | cons p l ih =>
    obtain ⟨order,hpall⟩ := ch
    obtain ⟨hp,_⟩ := hpall p List.mem_cons_self
    obtain ⟨head,order⟩ := List.pairwise_cons.mp order
    have ch' : Chart 29 l := ⟨order,fun a ha => hpall a (List.mem_cons_of_mem p ha)⟩
    let m := n / p ^ n.factorization p
    have hm := Nat.ordCompl_pos p hn.ne'
    have inc' : Covered 29 m l := by
      intro a ha ham lt
      rcases List.mem_cons.mp (inc a ha (ham.trans (Nat.ordCompl_dvd n p)) lt) with e|e
      · subst a; exact (Nat.not_dvd_ordCompl hp hn.ne' ham).elim
      · exact e
    have eq : part l m = part l n := by
      apply congrArg List.prod
      exact List.map_congr_left fun a ha => by
        dsimp only [m]; rw [Nat.factorization_ordCompl,Finsupp.erase_ne (head a ha).ne']
    have hx' : s*p^n.factorization p * part l m = x := by
      rw [eq,mul_assoc]; simpa [part] using hx
    have prod : 0 < part l m := by
      apply List.prod_pos
      intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact pow_pos (ch'.2 b hb).1.pos _
    have lt := (Nat.le_mul_of_pos_right _ prod).trans_lt (hx' ▸ hi : s*p^n.factorization p * part l m < upper)
    have tiny : n.factorization p < 24 := by
      by_contra! hh
      have g := Nat.pow_le_pow_right (show 0 < 2 by decide) hh
      have t := ((g.trans (Nat.pow_le_pow_left hp.two_le _)).trans (Nat.le_mul_of_pos_left _ sp)).trans_lt lt
      have hu : upper < 2^24 := by decide
      exact (hu.not_ge t.le)
    have nextStep := visit_ok (go := walk l) hp.pos tiny lt
      (show n.factorization p + 1 ∣ n.divisors.card from ⟨_,split hn hp⟩) h
    rw [split hn hp, Nat.mul_div_cancel_left _ (Nat.succ_pos _)] at nextStep
    have tot : s*p^n.factorization p * m = s*n := by
      rw [mul_assoc]; exact congrArg (s * ·) (Nat.ordProj_mul_ordCompl_eq_self n p)
    rw [← tot] at bound ⊢
    exact ih ch' inc' hm (Nat.mul_pos sp (pow_pos hp.pos _)) hx' bound nextStep

lemma rough_gcd {r : ℕ} (h : Rough 29 r) : r.gcd 223092870 = 1 := by
  apply Nat.coprime_iff_gcd_eq_one.mp
  apply Nat.coprime_of_dvd
  intro p hp hpr
  have le := h p hp hpr
  rw [show 223092870 = 2*3*5*7*11*13*17*19*23 by rfl]
  simp only [hp.dvd_mul]
  rintro ((((((((e|e)|e)|e)|e)|e)|e)|e)|e) <;> have := Nat.le_of_dvd (by decide) e <;> omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
lemma row_ok {r s : ℕ} (hr : 0 < r) (hb : r ≤ 146066) (h : Rough 29 r)
    (hx : member s r.divisors.card = true) (ok : row r = true) : avoid r s = true := by
  obtain ⟨ch,inc⟩ := table (by decide) checkBig h
  have bigEnough : r < 2^40 := by omega
  simp only [member,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at hx
  simp only [row,rough_gcd h,beq_self_eq_true,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq] at ok
  rcases hx with (⟨e,hs⟩|⟨e,hs⟩)|⟨e,hs⟩
  · have g := gate (d:=4) hr h check4 (by decide) e (hb.trans_lt (by decide +kernel)) (by decide) (by decide)
    exact List.all_eq_true.mp (ok.resolve_left g).1 _ hs
  · have g := gate hr h check4 (by decide) e (hb.trans_lt (by decide +kernel)) (by decide) (by decide)
    have v := gate hr h check6 (by decide) e (hb.trans_lt (by decide +kernel)) (by decide) (by decide)
    have hit := ((ok.resolve_left g).2.resolve_left v).1
    simp only [fits_ok ch inc hr bigEnough (by decide) e, Bool.not_true, Bool.false_eq_true,
      false_or] at hit
    exact List.all_eq_true.mp hit _ hs
  · have g := gate hr h check4 (by decide) e (hb.trans_lt (by decide +kernel)) (by decide) (by decide)
    have v := gate hr h check6 (by decide) e (hb.trans_lt (by decide +kernel)) (by decide) (by decide)
    have hit := ((ok.resolve_left g).2.resolve_left v).2
    simp only [fits_ok ch inc hr bigEnough (by decide) e, Bool.not_true, Bool.false_eq_true,
      false_or] at hit
    exact List.all_eq_true.mp hit _ hs

lemma run_ok {n k r : ℕ} (h : run k n = true) (le : n ≤ r) (hi : r < n+k) : row r = true := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [run, Bool.and_eq_true] at h
    by_cases e : n = r
    · exact e ▸ h.1
    · exact ih h.2 (by omega) (by omega)

lemma neighbours {q : ℕ} (odd : q%2 = 1) (div : 3 ∣ q) (b : q ≤ 213536830507)
    (i d : ℕ) (hi : i = 2 ∨ i = 4) (pos : i < q) (hd : 2 ≤ d)
    (e : (q-i).divisors.card = d) : fits small (q-i) d = true := by
  have h : Rough 5 (q-i) := by
    intro p hp dv
    by_contra! hlt
    have ge := hp.two_le
    interval_cases p
    · omega
    · omega
    · exact (by decide : ¬Nat.Prime 4) hp
  obtain ⟨ch,inc⟩ := table (by decide) checkSmall h
  exact fits_ok ch inc (by omega) (by omega) hd e

lemma start {q : ℕ} (odd : q%2 = 1) (div : 3 ∣ q) (bound : q ≤ 213536830507)
    (lo : lower ≤ part primes q) (hi : part primes q < upper)
    (e : q.divisors.card = 384) :
    ∃ r : ℕ, 0 < r ∧ r ≤ 146066 ∧ Rough 29 r ∧ part primes q*r = q ∧
      member (part primes q) r.divisors.card = true := by
  have eq : (List.range 29).filter (fun p => (decide (3 ≤ p) && isP p)) = primes := by decide +kernel
  have r : Rough 3 q := by
    intro p hp hd
    have := hp.two_le
    by_contra! h
    have : p = 2 := by omega
    subst p; omega
  obtain ⟨ch,inc⟩ := table (by decide) eq r
  have dx : 3 ∣ part primes q := by
    have hd := Nat.Prime.factorization_pos_of_dvd Nat.prime_three (show q ≠ 0 by omega) div
    exact dvd_trans (dvd_pow_self _ hd.ne') (List.dvd_prod (List.mem_map.mpr
      ⟨3,show 3 ∈ primes by decide,rfl⟩))
  rw [← one_mul q] at bound
  have hw := walk_ok ch inc (by omega) (by decide : 0 < 1) (one_mul _) lo hi dx bound
    (by rw [e]; exact checked)
  simpa only [one_mul] using hw

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma rows0 : run 8192 0 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma rows8192 : run 8192 8192 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma rows16384 : run 8192 16384 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma rows24576 : run 8192 24576 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma rows32768 : run 8192 32768 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma rows40960 : run 8192 40960 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma rows49152 : run 8192 49152 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma rows57344 : run 8192 57344 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma rows65536 : run 8192 65536 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma rows73728 : run 8192 73728 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma rows81920 : run 8192 81920 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma rows90112 : run 8192 90112 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma rows98304 : run 8192 98304 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma rows106496 : run 8192 106496 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma rows114688 : run 8192 114688 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma rows122880 : run 8192 122880 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma rows131072 : run 8192 131072 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private lemma rows139264 : run 6803 139264 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
lemma allRows {r : ℕ} (hb : r ≤ 146066) : row r = true := by
  by_cases h8192 : r < 8192
  · exact run_ok rows0 (by omega) (by omega)
  by_cases h16384 : r < 16384
  · exact run_ok rows8192 (by omega) (by omega)
  by_cases h24576 : r < 24576
  · exact run_ok rows16384 (by omega) (by omega)
  by_cases h32768 : r < 32768
  · exact run_ok rows24576 (by omega) (by omega)
  by_cases h40960 : r < 40960
  · exact run_ok rows32768 (by omega) (by omega)
  by_cases h49152 : r < 49152
  · exact run_ok rows40960 (by omega) (by omega)
  by_cases h57344 : r < 57344
  · exact run_ok rows49152 (by omega) (by omega)
  by_cases h65536 : r < 65536
  · exact run_ok rows57344 (by omega) (by omega)
  by_cases h73728 : r < 73728
  · exact run_ok rows65536 (by omega) (by omega)
  by_cases h81920 : r < 81920
  · exact run_ok rows73728 (by omega) (by omega)
  by_cases h90112 : r < 90112
  · exact run_ok rows81920 (by omega) (by omega)
  by_cases h98304 : r < 98304
  · exact run_ok rows90112 (by omega) (by omega)
  by_cases h106496 : r < 106496
  · exact run_ok rows98304 (by omega) (by omega)
  by_cases h114688 : r < 114688
  · exact run_ok rows106496 (by omega) (by omega)
  by_cases h122880 : r < 122880
  · exact run_ok rows114688 (by omega) (by omega)
  by_cases h131072 : r < 131072
  · exact run_ok rows122880 (by omega) (by omega)
  by_cases h139264 : r < 139264
  · exact run_ok rows131072 (by omega) (by omega)
  · exact run_ok rows139264 (by omega) (by omega)

/-- Exclusion without assuming a seven-term run. -/
theorem exclude {q : ℕ} (pos : 4 < q) (odd : q%2 = 1) (div : 3 ∣ q)
    (bound : q ≤ 213536830507) (lo : lower ≤ part primes q) (hi : part primes q < upper)
    (e : q.divisors.card = 384) (e2 : (q-2).divisors.card = 96)
    (e4 : (q-4).divisors.card = 24) : False := by
  obtain ⟨r,hr,hb,rough,prod,mem⟩ := start odd div bound lo hi e
  have ok := row_ok hr hb rough mem (allRows hb)
  have a := neighbours odd div bound 2 96 (Or.inl rfl) (by omega) (by decide) e2
  have b := neighbours odd div bound 4 24 (Or.inr rfl) pos (by decide) e4
  simp only [avoid,prod,bound,decide_true,a,b,Bool.and_self,Bool.not_true,Bool.false_eq_true] at ok

end Jump

theorem OMA.solution : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro q m hm kind div lo hi good
  by_contra! bad
  have odd : q%2 = 1 := by rcases kind with ⟨_,_,_⟩|⟨_,_,_⟩ <;> omega
  have pos : 4 < q := by rcases kind with ⟨_,_,_⟩|⟨_,_,_⟩ <;> omega
  have bound : q ≤ 213536830507 := by rcases kind with ⟨_,_,_⟩|⟨_,_,_⟩ <;> omega
  apply Jump.exclude pos odd div bound lo hi
  · rcases kind with ⟨_,h,rfl⟩|⟨_,h,rfl⟩
    · rw [good 6 (by decide),h]; rfl
    · rw [good 5 (by decide),h]; rfl
  · rcases kind with ⟨_,h,rfl⟩|⟨_,h,rfl⟩
    · rw [show m+6-2 = m+4 by omega,good 4 (by decide),h]; rfl
    · rw [show m+5-2 = m+3 by omega,good 3 (by decide),h]; rfl
  · rcases kind with ⟨_,h,rfl⟩|⟨_,h,rfl⟩
    · rw [show m+6-4 = m+2 by omega,good 2 (by decide),h]; rfl
    · rw [show m+5-4 = m+1 by omega,good 1 (by decide),h]; rfl
