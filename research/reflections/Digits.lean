import Walk

/-!
# Recovering one more base-three digit

Compare two walks with identical choices at three adjacent times.
The forward and backward normals give two congruences, and equality
of the two norms gives the third one. Together they improve the
middle congruence by one power of three.
-/

namespace TriCount

def Near (q : ℤ) (t u : V) :=
  q∣t.x-u.x ∧ q∣t.y-u.y ∧ q∣t.z-u.z

variable {q : ℤ} {N : ℕ} {t u : V}

theorem near_rev (h : Near q (rev t) (rev u)) : Near q t u := by
  have w := h.2.2
  simp only [rev,neg_sub_neg] at w
  exact ⟨h.1,h.2.1,by rw [←neg_sub];exact dvd_neg.mpr w⟩

theorem near_rotate (i : ℕ) (h : Near q (rotate i t) (rotate i u)) : Near q t u := by
  unfold Near rotate at h
  split_ifs at h
  · exact h
  · exact ⟨h.2.1,h.2.2,h.1⟩
  exact ⟨h.2.2,h.1,h.2.1⟩

theorem deeper (a : Point N t) (b : Point N u) (e : digit t=digit u)
    (h : Near q t u) (w : Near q (step t) (step u)) :
    q*3 ∣ sum t-sum u := by
  unfold step at w
  rw [e] at w
  have m := (near_rotate _ (near_rev w)).1
  change q∣t.x-2*height t-(u.x-2*height u) at m
  have d : q∣sum t-sum u := by
    rw [sum,sum,show t.x+t.y+t.z-(u.x+u.y+u.z)=t.x-u.x+(t.y-u.y)+(t.z-u.z) by ring]
    exact dvd_add (dvd_add h.1 h.2.1) h.2.2
  rw [height_eq a,height_eq b] at d ⊢
  have k : q∣height t-height u := by
    rw [show height t-height u=3*height t-3*height u-
      ((t.x-u.x)-(t.x-2*height t-(u.x-2*height u))) by ring]
    exact dvd_sub d (dvd_sub h.1 m)
  rw [←mul_sub,mul_comm q]
  exact mul_dvd_mul_left 3 k

theorem back_digit (a : Point N t) : digit (rev (step t))=(3-digit t)%3 := by
  rw [digit,reverse_height a,digit]
  omega

theorem deepen (a : Point N t) (b : Point N u) (e : digit t=digit u)
    (h : Near q t u) (w : Near q (step t) (step u)) :
    q*3 ∣ sum (rev (step t))-sum (rev (step u)) := by
  have em := congrArg (fun i : ℕ => (3-i)%3) e
  refine deeper (rev_point (step_point a)) (rev_point (step_point b))
    (by rw [back_digit a,back_digit b];exact em) ?_ ?_
  · apply near_rev
    simpa only [rev_twice] using w
  rw [inverse a,inverse b]
  apply near_rev
  simpa only [rev_twice] using h

theorem orthogonal (a : Point N t) (b : Point N u) (p : q≠0)
    {i j k : ℤ} (x : t.x-u.x=q*i) (y : t.y-u.y=q*j) (z : t.z-u.z=q*k) :
    3 ∣ 2*i+j := by
  have same := a.norm.trans b.norm.symm
  unfold Q at same
  have l : (t.x+u.x)*i+(t.y+u.y)*j+(t.z+u.z)*k=0 := by
    apply mul_left_cancel₀ p
    linear_combination same-(t.x+u.x)*x-(t.y+u.y)*y-(t.z+u.z)*z
  obtain ⟨r,h⟩ : 3∣t.x+u.x-2 := by have := a.a; have := b.a; omega
  obtain ⟨s,f⟩ : 3∣t.y+u.y-1 := by have := a.b; have := b.b; omega
  obtain ⟨m,g⟩ : 3∣t.z+u.z := by have := a.c; have := b.c; omega
  refine ⟨-(r*i+s*j+m*k),?_⟩
  linear_combination l-i*h-j*f-k*g

theorem raise (a : Point N t) (b : Point N u) (p : q≠0)
    (h : Near q t u) (f : q*3∣sum t-sum u) (g : q*3∣sum (rev t)-sum (rev u)) :
    Near (q*3) t u := by
  obtain ⟨⟨i,x⟩,⟨j,y⟩,⟨k,z⟩⟩ := h
  obtain ⟨r,l⟩ := f
  obtain ⟨s,m⟩ := g
  have o := orthogonal a b p x y z
  have c : i+j+k=3*r := by
    apply mul_left_cancel₀ p
    unfold sum at l
    linear_combination l-x-y-z
  have d : i+j-k=3*s := by
    apply mul_left_cancel₀ p
    simp only [sum,rev] at m
    linear_combination m-x-y+z
  unfold Near
  rw [x,y,z]
  exact ⟨mul_dvd_mul_left _ (by omega : 3∣i),
    mul_dvd_mul_left _ (by omega : 3∣j), mul_dvd_mul_left _ (by omega : 3∣k)⟩

end TriCount
