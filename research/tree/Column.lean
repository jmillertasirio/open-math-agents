import Offset

open OMA.S_oeis_a222603

namespace PracticalTree

namespace Cert

def column (n M D r c : ℕ) : Bool :=
  let j := c%256
  decide (j ≤ D) && packed (n-2-4*(r+M*j)) (c/256)

theorem columns {n M D a hi : ℕ} (pos : 0 < M)
    (regular : ∀ i, a+M*i < hi → Good n (a+M*i))
    (rows : Rows (column n M D) 0 M) :
    Covered n (a+M*D) hi := by
  intro k low high
  let r := (k-a)%M
  let l := (k-a)/M
  have eq : a+(r+M*l) = k := by
    unfold r l
    rw [Nat.mod_add_div]
    omega
  have ge : D ≤ l := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm]; omega)
  obtain ⟨c,ok⟩ := rows r (by omega) (Nat.mod_lt _ pos)
  simp only [column,Bool.and_eq_true,decide_eq_true_eq] at ok
  have sum : a+M*(l-c%256)+(r+M*(c%256)) = k := by
    have e := congrArg (M * ·) (Nat.sub_add_cancel (ok.1.trans ge))
    rw [mul_add] at e
    omega
  exact ⟨_,_,sum,regular _ (by omega),packed_ok ok.2⟩

/-- The remainder uses only divisors less than r. Thus scaling any
chosen divisors for the quotient by r cannot create a duplicate. -/
lemma scale {m a r : ℕ} (f : Filled m a) (pos : 0 < m) (ge : m ≤ a)
    (hr : 0 < r) (small : r ≤ a+1) : IsPractical (m*r) := by
  have mp := Nat.mul_pos pos hr
  refine ⟨mp,fun k hk => ?_⟩
  have lt := Nat.mod_lt k hr
  obtain ⟨s,hs,es⟩ := f (k%r) (by omega)
  obtain ⟨t,ht,et⟩ := f (k/r) ((Nat.div_le_of_le_mul (hk.trans_eq (mul_comm _ _))).trans ge)
  have disj : Disjoint s (t.image (r * ·)) := by
    rw [Finset.disjoint_left]
    intro d sd td
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp td
    have l := Nat.le_mul_of_pos_right r (Nat.pos_of_mem_divisors (ht hi))
    have h : r*i ≤ k%r := (Finset.single_le_sum (f := id)
      (fun _ _ => Nat.zero_le _) sd).trans_eq es
    omega
  refine ⟨s ∪ t.image (r * ·),?_,?_⟩
  · intro d hd
    refine Nat.mem_divisors.mpr ⟨?_,mp.ne'⟩
    rcases Finset.mem_union.mp hd with h|h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors (hs h)) _
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    rw [mul_comm m]
    exact mul_dvd_mul_left r (Nat.dvd_of_mem_divisors (ht hi))
  rw [Finset.sum_union disj,es,Finset.sum_image (by
    intro x _ y _ eq
    exact Nat.eq_of_mul_eq_mul_left hr eq)]
  change k%r + (∑ i ∈ t, r*id i) = k
  rw [← Finset.mul_sum,et,Nat.mod_add_div]

lemma regular (i : ℕ) (hi : 47616+65536*i < 25000000000) :
    Good 100000000000 (47616+65536*i) := by
  have f : Filled 262144 524287 := power start (by decide) (by decide : 0 < 2)
    (by decide) (by decide) 18
  unfold Good
  rw [show 100000000000-4*(47616+65536*i) = 262144*(381469-i) by omega]
  exact scale f (by decide) (by decide) (by omega) (by omega)

abbrev outer := column 100000000000 65536 222

end Cert

end PracticalTree
