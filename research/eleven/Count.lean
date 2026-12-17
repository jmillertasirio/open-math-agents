import Listed

/-!
# Exact number of admissible residue classes for A373615

Split the seven primes into three coprime moduli. The three local pairs of
counts involve at most 437 residues each. The Chinese remainder theorem
then computes the global count without enumerating 37 million elements.
-/
namespace HendecagonalCount
open Hendecagonal HendecagonalTable OMA.S_oeis_a373615

def periodic (d : ℕ) (f : ℕ → ℕ) :=
  ∀ x y : ℕ, x ≡ y [MOD d] → f x = f y

def total (d : ℕ) [NeZero d] (f : ℕ → ℕ) := ∑ x : ZMod d, f x.val

theorem per_product {m n : ℕ} {f g : ℕ → ℕ} (hf : periodic m f) (hg : periodic n g) :
    periodic (m*n) (fun x => f x * g x) := by
  intro x y h
  dsimp only
  rw [hf x y (h.of_dvd (dvd_mul_right _ _)),hg x y (h.of_dvd (dvd_mul_left _ _))]

theorem total_product {m n : ℕ} [NeZero m] [NeZero n] {f g : ℕ → ℕ}
    (hc : m.Coprime n) (hf : periodic m f) (hg : periodic n g) :
    total (m*n) (fun x => f x * g x) = total m f * total n g := by
  unfold total
  calc
    _ = ∑ y : ZMod m × ZMod n, f y.1.val * g y.2.val := by
      refine Fintype.sum_equiv (ZMod.chineseRemainder hc).toEquiv _ _ (fun x => ?_)
      change f x.val * g x.val =
        f ((ZMod.chineseRemainder hc) x).1.val * g ((ZMod.chineseRemainder hc) x).2.val
      have h : (ZMod.chineseRemainder hc) x = (↑x.val,↑x.val) := by
        have e := map_natCast (ZMod.chineseRemainder hc) x.val
        rw [ZMod.natCast_zmod_val] at e
        exact e
      rw [h]
      exact congrArg₂ Nat.mul
        (hf _ _ (by rw [ZMod.val_natCast]; exact (Nat.mod_modEq ..).symm))
        (hg _ _ (by rw [ZMod.val_natCast]; exact (Nat.mod_modEq ..).symm))
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.sum_mul]
      simp only [Finset.mul_sum]

def signal (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

theorem signal_eq {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    signal p = signal q := by
  by_cases hp : p
  · simp [signal,hp,h.mp hp]
  · simp [signal,hp,mt h.mpr hp]

def weak (n : ℕ) := signal (¬ SmallSplit (72*n+49))
def strong (n : ℕ) := signal (¬ SmallSplit (72*n+49) ∧ ¬ SmallFactor (72*n+49))

def noneAt (p q : ℕ) [NeZero p] [NeZero q] (n : ℕ) :=
  signal (¬ Simple (72*n+49) p ∧ ¬ Simple (72*n+49) q)

def oneAt (p q : ℕ) [NeZero p] [NeZero q] (n : ℕ) :=
  signal ((Simple (72*n+49) p ∧ ¬ Simple (72*n+49) q) ∨
    (¬ Simple (72*n+49) p ∧ Simple (72*n+49) q))

theorem stable {d p x y : ℕ} (h : x ≡ y [MOD d]) (hp : p ∣ d) :
    Simple x p ↔ Simple y p := by
  have he := h.of_dvd hp
  exact ⟨fun ⟨a,ha,hx⟩ => ⟨a,ha,hx.trans he⟩,fun ⟨a,ha,hy⟩ => ⟨a,ha,hy.trans he.symm⟩⟩

theorem weak_per : periodic 385 weak := by
  intro x y h
  have he := (h.mul_left 72).add_right 49
  apply signal_eq
  unfold SmallSplit
  rw [stable he (by decide : 5 ∣ 385),stable he (by decide : 7 ∣ 385),
    stable he (by decide : 11 ∣ 385)]

theorem strong_per : periodic 385 strong := by
  intro x y h
  have he := (h.mul_left 72).add_right 49
  apply signal_eq
  unfold SmallSplit SmallFactor
  rw [stable he (by decide : 5 ∣ 385),stable he (by decide : 7 ∣ 385),
    stable he (by decide : 11 ∣ 385),he.dvd_iff (by decide : 5 ∣ 385),
    he.dvd_iff (by decide : 7 ∣ 385),he.dvd_iff (by decide : 11 ∣ 385)]

theorem none_per (p q : ℕ) [NeZero p] [NeZero q] : periodic (p*q) (noneAt p q) := by
  intro x y h
  have he := (h.mul_left 72).add_right 49
  apply signal_eq
  rw [stable he (dvd_mul_right _ _),stable he (dvd_mul_left _ _)]

theorem one_per (p q : ℕ) [NeZero p] [NeZero q] : periodic (p*q) (oneAt p q) := by
  intro x y h
  have he := (h.mul_left 72).add_right 49
  apply signal_eq
  rw [stable he (dvd_mul_right _ _),stable he (dvd_mul_left _ _)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem local_counts :
    total 385 weak = 72 ∧ total 385 strong = 30 ∧
    total (13*17) (noneAt 13 17) = 63 ∧ total (13*17) (oneAt 13 17) = 110 ∧
    total (19*23) (noneAt 19 23) = 120 ∧ total (19*23) (oneAt 19 23) = 218 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem bool_signal (p : Prop) [Decidable p] : signal p = (decide p).toNat := by
  by_cases h : p <;> simp [signal,h]

/-- First two inputs record a small split or small divisor. The last
four record splits among the remaining primes. -/
theorem partition :
    ∀ u v a b c d : Bool,
      (!(u || ((v && (a || (b || (c || d)))) ||
        (a && (b || (c || d)) || ((b && (c || d)) || (c && d)))))).toNat =
      (!u).toNat * ((!a && !b).toNat * (!c && !d).toNat) +
      (!u && !v).toNat * (((a && !b) || (!a && b)).toNat * (!c && !d).toNat) +
      (!u && !v).toNat * ((!a && !b).toNat * ((c && !d) || (!c && d)).toNat) := by
  decide +kernel

def residual (n : ℕ) := signal (¬ Excluded (72*n+49))

theorem decide_and' (a b : Prop) [Decidable a] [Decidable b] :
    decide (a ∧ b) = (decide a && decide b) := by
  by_cases h : a <;> simp [h]

theorem decide_or' (a b : Prop) [Decidable a] [Decidable b] :
    decide (a ∨ b) = (decide a || decide b) := by
  by_cases h : a <;> simp [h]

theorem decomposition (n : ℕ) :
    residual n =
      weak n * (noneAt 13 17 n * noneAt 19 23 n) +
      strong n * (oneAt 13 17 n * noneAt 19 23 n) +
      strong n * (noneAt 13 17 n * oneAt 19 23 n) := by
  unfold residual weak strong noneAt oneAt Excluded MediumSplit TwoSplit
  simp only [bool_signal,decide_not,decide_and',decide_or']
  apply partition

theorem three_groups {f g h : ℕ → ℕ} (hf : periodic 385 f)
    (hg : periodic (13*17) g) (hh : periodic (19*23) h) :
    total 37182145 (fun n => f n * (g n * h n)) =
      total 385 f * (total (13*17) g * total (19*23) h) := by
  exact (total_product (by decide) hf (per_product hg hh)).trans
    (congrArg (total 385 f * ·) (total_product (by decide) hg hh))

theorem separate_sum {d : ℕ} [NeZero d] (f g : ℕ → ℕ) :
    total d (fun x => f x + g x) = total d f + total d g :=
  Finset.sum_add_distrib

theorem residual_count : total 37182145 residual = 1352340 := by
  have decomp := funext decomposition
  obtain ⟨a,b,c,d,e,f⟩ := local_counts
  rw [decomp,separate_sum,separate_sum,
    three_groups weak_per (none_per 13 17) (none_per 19 23),
    three_groups strong_per (one_per 13 17) (none_per 19 23),
    three_groups strong_per (none_per 13 17) (one_per 19 23),
    a,b,c,d,e,f]

theorem count_by_complement {d : ℕ} [NeZero d] (p : ℕ → Prop) [DecidablePred p]
    (a b : ℕ) (h : total d (fun n => signal (¬ p n)) = a) (he : d = b + a) :
    (Finset.univ.filter (fun x : ZMod d => p x.val)).card = b := by
  unfold total signal at h
  rw [Finset.sum_boole,Nat.cast_id] at h
  have full := Finset.card_filter_add_card_filter_not
    (s:=Finset.univ) (fun x : ZMod d => p x.val)
  rw [h,Finset.card_univ,ZMod.card] at full
  exact Nat.add_right_cancel (full.trans he)

theorem excluded_count :
    (Finset.univ.filter (fun x : ZMod 37182145 => Excluded (72*x.val+49))).card =
       35829805 :=
  count_by_complement (d:=37182145) (fun n => Excluded (72*n+49))
    1352340 35829805 residual_count (by decide)

theorem same_status {x y : ℕ} (h : x ≡ y [MOD 37182145]) :
    Excluded (72*x+49) ↔ Excluded (72*y+49) := by
  have he := (h.mul_left 72).add_right 49
  unfold Excluded SmallSplit SmallFactor MediumSplit TwoSplit
  rw [stable he (by decide : 5 ∣ 37182145),stable he (by decide : 7 ∣ 37182145),
    stable he (by decide : 11 ∣ 37182145),stable he (by decide : 13 ∣ 37182145),
    stable he (by decide : 17 ∣ 37182145),stable he (by decide : 19 ∣ 37182145),
    stable he (by decide : 23 ∣ 37182145),he.dvd_iff (by decide : 5 ∣ 37182145),
    he.dvd_iff (by decide : 7 ∣ 37182145),he.dvd_iff (by decide : 11 ∣ 37182145)]

/-- All numbers above the proposed maximum in the certified classes work. -/
theorem certified_classes :
    ∃ s : Finset (ZMod 37182145), s.card = 35829805 ∧
      ∀ n : ℕ, 105712 < n → (n : ZMod 37182145) ∈ s → IsRepresentable n := by
  refine ⟨Finset.univ.filter (fun x => Excluded (72*x.val+49)),excluded_count,?_⟩
  intro n hn hm
  have h := (Finset.mem_filter.mp hm).2
  rw [ZMod.val_natCast] at h
  exact represented (of_excluded n hn ((same_status (Nat.mod_modEq n 37182145)).mp h))

end HendecagonalCount
