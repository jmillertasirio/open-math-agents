import Mark

open OMA.S_oeis_a222603

namespace PracticalTree

namespace Cert

/-- Each shift j comes with a certificate for the second summand.
An unsuccessful certificate contributes no bits. -/
def shifts (n M r mask : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | len+1, bits =>
    if bits = 0 then 0 else
    let j := bits%65536
    let rest := shifts n M r mask len (bits/65536/maskCode)
    if packed (n-2-4*(r+M*j)) (bits/65536%maskCode) then
      (mask <<< j) ||| rest
    else rest

lemma shifted {n M r mask len bits a : ℕ} (mk : Marks n a M mask)
    {q : ℕ} (flag : (shifts n M r mask len bits).testBit q) :
    Split n (a+r+M*q) := by
  induction len generalizing bits with
  | zero => simp [shifts] at flag
  | succ len ih =>
    rw [shifts] at flag
    split at flag
    · simp at flag
    dsimp only at flag
    split at flag
    · rw [Nat.testBit_or,Bool.or_eq_true] at flag
      rcases flag with h|h
      · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        have eq := congrArg (M * ·) (Nat.sub_add_cancel h.1)
        rw [mul_add] at eq
        refine ⟨_,r+M*(bits%65536),?_,mk _ h.2,?_⟩
        · omega
        exact packed_ok (by assumption)
      exact ih h
    exact ih flag

def line (n M L U len mask r bits : ℕ) : Bool :=
  let goal := intervalMask L U
  decide (goal &&& shifts n M r mask len bits = goal)

/-- A common first-summand mask is shifted separately for each second
residue. The shifts in a row must cover a consecutive quotient range. -/
theorem grid {n M L U len mask a : ℕ} (pos : 0 < M)
    (mk : Marks n a M mask) (rows : Rows (line n M L U len mask) 0 M) :
    Covered n (a+M*L) (a+M*U) := by
  intro k low high
  let r := (k-a)%M
  let q := (k-a)/M
  have eq : a+r+M*q = k := by
    unfold r q
    rw [Nat.add_assoc,Nat.mod_add_div]
    omega
  have lo : L ≤ q := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm]; omega)
  have hi : q < U := (Nat.div_lt_iff_lt_mul pos).mpr (by rw [mul_comm]; omega)
  obtain ⟨bits,ok⟩ := rows r (by omega) (Nat.mod_lt _ pos)
  rw [← eq]
  exact shifted mk (contains_interval (of_decide_eq_true ok) lo hi)

end Cert

end PracticalTree
