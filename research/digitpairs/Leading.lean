import Reading

namespace DigitPairs

abbrev Digit := Fin 10

def value (s : List Digit) := readEdges (fun x _ => x.val) 0 s

def cycleDiff (s : List Digit) := readEdges edgeDifference (s.headD 0) s

def base (s : List Digit) := 10^s.length - 1

def headDiff (b : Digit) (hi : List Digit) :=
  readEdges edgeDifference ((b :: hi).getLast (by simp)) (b :: hi)

/-- The necessary leading equations for an upper block b :: v and
fixed upper part b :: hi, in the least significant digit first convention. -/
structure Leading (b : Digit) (v hi : List Digit) (e i j : ℕ) : Prop where
  ipos : 0 < i
  jpos : 0 < j
  input : 2 * 10^e * base (b::v) * (value (b::v) + base (b::v) * value (b::hi)) = i^2
  output : 2 * 10^e * base (b::v) * (cycleDiff (b::v) + base (b::v) * headDiff b hi) = j^2

theorem quadratic_coefficient (A B C q i d : ℕ) (hq : 0 < q)
    (h : ∀ k : Fin 3, let s := ∑ n ∈ Finset.range k.val, q^n
      2*(A*s^2+B*s+C) = (i+d*s)*(i+d*s+1)) : 2*A = d^2 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num [Finset.sum_range_succ] at h0 h1 h2
  have he : q * (1+q) * (2*A) = q * (1+q) * d^2 := by
    linear_combination h2 - (q+1)*h1 + q*h0
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < q*(1+q)) he

theorem leading_coefficient (lo u mid v hi : List Digit) (a b top : Digit)
    (hw : u.length = v.length) (g : Digit → Digit → ℕ) (i d : ℕ)
    (h : ∀ k : Fin 3, let s := ∑ n ∈ Finset.range k.val, (10 ^ (u.length+1))^n
      2 * readEdges g top (lo ++ ((List.replicate k.val (a :: u)).flatten ++ ((a :: mid) ++
        ((List.replicate k.val (b :: v)).flatten ++ (b :: hi))))) =
          (i+d*s)*(i+d*s+1)) :
    2 * 10^(lo.length+(mid.length+1)) * base (b::v) *
      (readEdges g b (b::v) + base (b::v) * readEdges g top (b::hi)) = d^2 := by
  obtain ⟨B,C,hq⟩ := reading_quadratic lo u mid v hi a b top hw g
  dsimp only at h
  simp_rw [hq] at h
  have hc := quadratic_coefficient _ B C _ i d (by positivity) h
  simp only [base, List.length_cons, hw, pow_add] at hc ⊢
  linear_combination hc

theorem leading_of_samples (lo u mid v hi : List Digit) (a b : Digit)
    (htop : 0 < ((b :: hi).getLast (by simp)).val) (hw : u.length = v.length)
    (i di j dj : ℕ) (hdi : 0 < di) (hdj : 0 < dj)
    (h :
      let m := fun k : ℕ => Nat.ofDigits 10
        ((lo ++ (List.replicate k (a :: u)).flatten ++ (a :: mid) ++
            (List.replicate k (b :: v)).flatten ++ (b :: hi)).map Fin.val)
      let q : ℕ := 10 ^ (u.length + 1)
      let s := fun k : ℕ => ∑ r ∈ Finset.range k, q ^ r
      ∀ k : Fin 3,
        2 * m k = (i + di * s k) * (i + di * s k + 1) ∧
        2 * OMA.S_oeis_a087597.a040115 (m k) = (j + dj * s k) * (j + dj * s k + 1)) :
    Leading b v hi (lo.length+(mid.length+1)) di dj := by
  dsimp only at h
  let upper := b :: hi
  have hu : upper ≠ [] := List.cons_ne_nil _ _
  let t := upper.getLast hu
  let pref := fun k : ℕ => lo ++ (List.replicate k (a :: u)).flatten ++ (a :: mid) ++
      (List.replicate k (b :: v)).flatten
  have word (k : ℕ) : (pref k ++ upper.dropLast) ++ [t] = pref k ++ upper := by
    rw [List.append_assoc, List.dropLast_append_getLast hu]
  refine ⟨hdi,hdj,?_,?_⟩
  · rw [show value (b::v) = readEdges (fun x _ => x.val) b (b::v) from
      (read_digits _ 0).trans (read_digits _ b).symm]
    apply leading_coefficient lo u mid v hi a b 0 hw (fun x _ => x.val) i di
    intro k
    rw [read_digits]
    simpa only [List.append_assoc] using (h k).1
  · apply leading_coefficient lo u mid v hi a b t hw edgeDifference j dj
    intro k
    have hv : OMA.S_oeis_a087597.a040115
        (Nat.ofDigits 10 ((pref k ++ upper).map Fin.val)) =
        readEdges edgeDifference t (pref k ++ upper) := by
      rw [← word k, read_differences]
      unfold OMA.S_oeis_a087597.a040115
      rw [decimal_digits (pref k ++ upper.dropLast) t htop]
      rfl
    have ht := (h k).2
    rw [hv] at ht
    simpa only [pref, upper, List.append_assoc] using ht

end DigitPairs
