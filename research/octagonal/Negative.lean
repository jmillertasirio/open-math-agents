import T11L1

/-! Small rejection tests on the actual first layer at 11. -/
namespace Oct.Shift.Lattice.P11.Negative

theorem chart_error :
    coefficients 11 {chart with u := V.zero}=false := by decide +kernel

theorem matrix_error :
    good {(movesP 0) with u := V.zero} 11=false := by decide +kernel

theorem missing_parameter :
    classify 11 chart 0 {r0 with keep := r0.keep.tail}=false := by decide +kernel

theorem inverse_error :
    let s := {r0 with pair := fun i j => (0,(r0.pair i j).2)}
    s.keep.all (checkAt 11 chart 0 S1 s)=false := by decide +kernel

theorem index_error :
    let s := {r0 with pair := fun i j => ((r0.pair i j).1,S1.T.n)}
    s.keep.all (checkAt 11 chart 0 S1 s)=false := by decide +kernel

theorem empty_table :
    let s := {S1 with T := {S1.T with n := 0}}
    r0.keep.all (checkAt 11 chart 0 s r0)=false := by decide +kernel

theorem equal_ranks :
    let s := {S1 with rate := fun _ => 1}
    r0.keep.all (checkAt 11 chart 0 s r0)=false := by decide +kernel

end Oct.Shift.Lattice.P11.Negative
