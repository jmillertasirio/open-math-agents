import Project

/-!
# At most four outgoing points per natural representation

The triangular sign is forced by the parity of the last coordinate.
The only labels needed are the ordering and the sign of Z.
-/

namespace Multiplicity

open TriCount

variable {n : ℕ} {t u v w : V}

theorem encode {i j k : ℕ} (p : (6*(k:ℤ)-1)^2+3*(2*(i:ℤ)+1)^2+24*(j:ℤ)^2=24*(n:ℤ)+4) :
    (i,j,k) ∈ reps n := by
  apply member.mpr
  change i*(i+1)/2+j^2+k*(3*k-1)/2=n
  have a : 2*(i*(i+1)/2)=i*(i+1) := by
    have : 2 ∣ i*(i+1) := by
      rcases Nat.even_or_odd i with ⟨l,h⟩|⟨l,h⟩
      · exact dvd_mul_of_dvd_left (show 2 ∣ i by omega) _
      exact dvd_mul_of_dvd_right (show 2 ∣ i+1 by omega) _
    omega
  have b : 2*(k*(3*k-1)/2)=k*(3*k-1) := by
    have : 2 ∣ k*(3*k-1) := by
      rcases Nat.even_or_odd k with ⟨l,h⟩|⟨l,h⟩
      · exact dvd_mul_of_dvd_left (show 2 ∣ k by omega) _
      exact dvd_mul_of_dvd_right (show 2 ∣ 3*k-1 by omega) _
    omega
  have e : i*(i+1)+2*j^2+k*(3*k-1)=2*n := by
    cases k with
    | zero =>
      simp at p ⊢
      zify
      linarith only [p]
    | succ k =>
      zify [show 1≤3*(k+1) by omega]
      push_cast at p
      linarith only [p]
  omega

theorem project_mem (p : Ordered n v) : project v ∈ reps n := by
  obtain ⟨a,b,c,_⟩ := restrictions p
  have x : 6*(((X v+1)/6).toNat:ℤ)-1=X v := by omega
  have y : 2*(((Y v).natAbs/2:ℕ):ℤ)+1=|(Y v)| := by
    rw [abs_eq_max_neg]
    omega
  unfold project
  apply encode
  rw [x,y,Int.natCast_natAbs,sq_abs,sq_abs]
  exact projection p

theorem project_inj (p : Ordered n v) (q : Ordered n w) (e : project v=project w)
    (s : decide (0≤Z v)=decide (0≤Z w)) : v=w := by
  obtain ⟨px,pr,py,pc,p₁,p₂⟩ := restrictions p
  obtain ⟨qx,qr,qy,qc,q₁,q₂⟩ := restrictions q
  simp only [project,Prod.mk.injEq] at e
  have x : X v=X w := by omega
  have y : Y v=Y w := by omega
  have z : Z v=Z w := by
    by_cases c : 0≤Z v
    · have d := of_decide_eq_true (s.symm.trans (decide_eq_true c))
      omega
    have d := of_decide_eq_false (s.symm.trans (decide_eq_false c))
    omega
  unfold X at x
  apply V.ext <;> omega

def code (t : V) : Solution × Bool × Bool :=
  (project (source t),label t,decide (0≤Z (source t)))

theorem outgoing (S : Finset V) (h : ∀ v∈S, Point (radius n) v)
    (p : ∀ v∈S, Out v) : S.card ≤ 4*OeisA240088.a n := by
  let R : Finset (Solution × Bool × Bool) := reps n ×ˢ Finset.univ ×ˢ Finset.univ
  have e : R.card=4*OeisA240088.a n := by
    simp only [R,Finset.card_product,Finset.card_univ,Fintype.card_bool,solution_count]
    ring
  rw [←e]
  apply Finset.card_le_card_of_injOn code
  · intro t i
    exact Finset.mem_product.mpr ⟨project_mem (ordered_source (h _ i) (p _ i)),
      Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩⟩
  intro t i u j g
  simp only [code,Prod.mk.injEq] at g
  apply source_inj (h _ i) (h _ j) g.2.1
  exact project_inj (ordered_source (h _ i) (p _ i)) (ordered_source (h _ j) (p _ j))
    g.1 g.2.2

end Multiplicity
