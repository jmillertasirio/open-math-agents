import Packed

/-!
# The zero residue

When p divides the norm, the two parameter lines in the secant
argument coincide. We check all the points on the conic instead.
A single rejected matrix also excludes the zero vector, even when
the norm is a multiple of p².
-/

namespace Oct.Shift.Lattice

def ZeroCase (p d : ℕ) := p∣d
abbrev Ram (d p : ℕ) := Frame d p ZeroCase

variable {p d : ℕ} {t v : V} {A : M}

def forbidden (p : ℕ) (A : M) := good A p && decide (A.v.y%2=0)

theorem primitive (b : Ram d p) (r : Ready d t) (g : forbidden p A=true) :
    ¬t.divides p := by
  simp only [forbidden,Bool.and_eq_true,decide_eq_true_eq] at g
  intro z
  obtain ⟨w,e⟩ := z.out
  have odd : (p:ℤ)%2=1 := by have h := b.odd;omega
  have k := send b r odd g.1 (by rw [e,right_scale];exact div_scale _ _)
  have := k.1
  omega

def values (p : ℕ) : List ℤ := (List.range p).map Int.ofNat

def plane (p : ℕ) : List V :=
  ⟨0,0,1⟩ :: ((values p).map (fun j => ⟨0,1,j⟩) ++
    (values p).flatMap (fun i => (values p).map (fun j => ⟨1,i,j⟩)))

theorem in_values (x : ℤ) (h : 1<(p:ℤ)) : x%p∈values p := by
  have v := Int.emod_nonneg x (by omega : (p:ℤ)≠0)
  have w := Int.emod_lt_of_pos x (show 0<(p:ℤ) by omega)
  exact List.mem_map.mpr ⟨(x%p).toNat,List.mem_range.mpr (by omega),Int.toNat_of_nonneg v⟩

theorem plane_point (hp : p.Prime) (z : ¬t.divides p) :
    ∃ a : ℤ, IsCoprime a p ∧ (t.scale a).red p ∈ plane p := by
  have l := firstLevel hp
  by_cases i : (p:ℤ)∣t.x
  · by_cases j : (p:ℤ)∣t.y
    · obtain ⟨a,c,e⟩ := inverse (l.cp (show ¬(p:ℤ)∣t.z from fun h => z ⟨i,j,h⟩)) l.large
      refine ⟨a,c,?_⟩
      have f := Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left i a)
      have g := Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left j a)
      simp [plane,V.red,V.scale,e,f,g]
    obtain ⟨a,c,e⟩ := inverse (l.cp j) l.large
    refine ⟨a,c,List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl ?_)))⟩
    exact List.mem_map.mpr ⟨_,in_values (t.z*a) l.large,
      V.ext (Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left i a)).symm e.symm rfl⟩
  obtain ⟨a,c,e⟩ := inverse (l.cp i) l.large
  refine ⟨a,c,List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr ?_)))⟩
  exact List.mem_flatMap.mpr ⟨_,in_values (t.y*a) l.large,
    List.mem_map.mpr ⟨_,in_values (t.z*a) l.large,V.ext e.symm rfl rfl⟩⟩

theorem conic_point (b : Ram d p) (r : Ready d t) (z : ¬t.divides p) :
    ∃ u ∈ plane p, K u%p=0 ∧ Ray p t u := by
  obtain ⟨a,c,e⟩ := plane_point b.prime z
  refine ⟨_,e,?_,Ray.red t c⟩
  have x := Int.mod_modEq (t.scale a).x (p:ℤ)
  have y := Int.mod_modEq (t.scale a).y (p:ℤ)
  have g := Int.mod_modEq (t.scale a).z (p:ℤ)
  have h : K ((t.scale a).red p) ≡ K (t.scale a) [ZMOD (p:ℤ)] :=
    (((x.pow 2).add (x.mul y)).add ((y.pow 2).mul_left 9)).add ((g.pow 2).mul_left 70)
  rw [h.eq,scale,r.norm]
  exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right (by exact_mod_cast b.hit) _)

def blocked (p : ℕ) (v : V) (i : ℕ) (A : M) :=
  good A p && (A.ev v).vanish p &&
    (decide (A.v.y%2=0) || decide ((A.ev (lo i)).x%3=0))

theorem blocked_out {i : ℕ} (b : Ram d p) (r : Ready d t)
    (x : Ray 3 t (lo i)) (y : Ray p t v) (g : blocked p v i A=true) : False := by
  simp only [blocked,Bool.and_eq_true,Bool.or_eq_true_iff,decide_eq_true_eq,vanish_iff] at g
  obtain ⟨⟨u,w⟩,e⟩ := g
  have odd : (p:ℤ)%2=1 := by have h := b.odd;omega
  obtain ⟨eq,s,sr,f⟩ := send b r odd u (y.div w)
  rcases e with h|h
  · omega
  have cp : IsCoprime (p:ℤ) 3 := (b.cp3 (firstLevel b.prime)).symm
  obtain ⟨j,c,z,q⟩ := x
  have h' : 3∣(A.ev (lo i)).x := Int.dvd_iff_emod_eq_zero.mpr h
  rw [q,right_add,right_scale,right_scale,f] at h'
  change 3 ∣ s.x*p*j+(A.ev z).x*3 at h'
  exact sr.unit (cp.symm.dvd_of_dvd_mul_right (c.symm.dvd_of_dvd_mul_right
    ((dvd_add_left (dvd_mul_left _ _)).mp h')))

def on_conic (p : ℕ) (L : V → M) (T : Table) (v : V) :=
  if K v%p=0 then
    (List.range 3).all fun i => blocked p v i (L v) ||
      (List.range T.n).any fun j => decide (T.get j=⟨i,v⟩)
  else true

theorem conic_cover {T : Table} {L : V → M} (b : Ram d p)
    (g : forbidden p A=true) (c : (plane p).all (on_conic p L T)=true) :
    Cover d p T := by
  intro t r
  obtain ⟨i,h,x⟩ := low_correct b r
  obtain ⟨v,e,u,y⟩ := conic_point b r (primitive b r g)
  have s := List.all_eq_true.mp c v e
  rw [on_conic,if_pos u] at s
  have k := List.all_eq_true.mp s i (List.mem_range.mpr h)
  rw [Bool.or_eq_true] at k
  rcases k with f|f
  · exact (blocked_out b r x y f).elim
  obtain ⟨j,w,z⟩ := List.any_eq_true.mp f
  exact ⟨j,List.mem_range.mp w,by rw [of_decide_eq_true z];exact ⟨x,y⟩⟩

end Oct.Shift.Lattice
