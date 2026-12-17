import Window

namespace DigitPairs
namespace Rotation

def previous (u : ℕ) := (u+u%10*M)/10

theorem next_previous (u : ℕ) : 10*previous u ≡ u [MOD M] := by
  have he : 10*previous u = u+u%10*M := by unfold previous M P; omega
  rw [he]
  simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_left M (u%10))).add_left u

def rewind (u : ℕ) : ℕ → ℕ
  | 0 => u
  | n+1 => previous (rewind u n)

theorem undo (u n : ℕ) : 10^n*rewind u n ≡ u [MOD M] := by
  induction n with
  | zero => simp [rewind,Nat.ModEq]
  | succ n ih =>
    rw [pow_succ,mul_assoc,rewind]
    exact ((next_previous _).mul_left _).trans ih

/-- The two complete sets of finite checks used for comparison. Either
one suffices. Each has P unit cases and one nonzero multiple of P. -/
def Forward (n : ℕ) : Prop :=
  ¬ Window n (3*P) ∧ ∀ j < P, ¬ Window n (3+P*j)

def Backward (n : ℕ) : Prop :=
  ¬ Window n (rewind P (n+1)) ∧
  ∀ j < P, ¬ Window n (rewind (1+P*j) (n+1))

theorem forward {n : ℕ} (h : Forward n) : ¬ Unresolved 3 := by
  rintro ⟨v,hv,T⟩
  rcases hv with rfl | ⟨j,hj,rfl⟩
  · exact h.1 (T.window n)
  exact h.2 j hj (T.window n)

theorem backward {n : ℕ} (h : Backward n) : ¬ Unresolved 1 := by
  rintro ⟨v,hv,T⟩
  have hw := (T.before (undo v (n+1))).window n
  rcases hv with rfl | ⟨j,hj,rfl⟩
  · rw [one_mul] at hw
    exact h.1 hw
  exact h.2 j hj hw

def Checked : Prop := (∃ n, Forward n) ∨ ∃ n, Backward n

theorem suffices_one (h : Checked) :
    ∃ r, 0 < r ∧ r < P ∧ ¬ Unresolved r := by
  rcases h with ⟨_,hf⟩|⟨_,hb⟩
  · exact ⟨3,by decide,by decide,forward hf⟩
  exact ⟨1,by decide,by decide,backward hb⟩

theorem checked_certificate (h : Checked) (H : OMA.R_oeis_a087597_R1.H2) :
    ∃ p, Outside p := by
  obtain ⟨r,h0,hlt,hu⟩ := suffices_one h
  exact (certificate H h0 hlt).resolve_right hu

theorem checked_sample (hc : Checked) (lo u mid v hi : List Digit) (a b : Digit)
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
    ∃ p, Outside p ∧ p^2 ∣ 10^(u.length+1)-1 := by
  rw [hw]
  obtain ⟨Q,x,y,W⟩ := (leading_of_samples lo u mid v hi a b htop hw i di j dj hdi hdj h).witness
  obtain ⟨r,h0,hlt,hu⟩ := suffices_one hc
  have hh := route W.joint (fun hd => ⟨Q,x,y,dvd_refl _,hd,W.toPair⟩) h0 hlt
  obtain ⟨p,hp,hd⟩ := hh.resolve_right hu
  exact ⟨p,hp,hd.trans W.divides⟩

theorem checked_blocks {s : Finset Block} (h : Checked)
    (hs : IsSquare (s.lcm Block.den)) (hv : ∃ u ∈ s, ∃ d ∈ u.word, d ≠ u.units) :
    ∃ u ∈ s, ∃ p, Outside p ∧ p^2 ∣ u.den ∧ p^2 ∣ 10^u.word.length-1 := by
  obtain ⟨r,h0,hlt,hu⟩ := suffices_one h
  obtain ⟨u,hm,p,hp,hd⟩ := (blocks hs hv h0 hlt).resolve_right hu
  exact ⟨u,hm,p,hp,hd,hd.trans u.divides⟩

end Rotation
end DigitPairs
