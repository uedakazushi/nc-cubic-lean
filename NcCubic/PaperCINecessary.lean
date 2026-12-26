/- The necessary bound on the excess follows from adjunction
and low-twist vanishing on the punctured cone. -/
module
public import NcCubic.PaperCIFaithful
public import NcCubic.PaperCIOverlap
public import NcCubic.PaperCIRegular

@[expose] public noncomputable section
namespace NcCubic.Paper.Adjunction
open AlgebraicGeometry Geometry LowTwist
variable {r n : ℕ} (Z : Variety r n)

theorem bivector_zero (hn : 3 ≤ n) (hs : 3 ≤ excess Z) (π : AlgebraicBivector Z.proj) :
    π = 0 := by
  let : Smooth Z.proj := Z.smooth
  let B := algebraicBivectorBiderivation Z.proj π
  have hb := algebraicBivectorBiderivation_isRelative Z.proj π
  have he := (chart_compatible Z B hb).entries_eq_zero hn hs
  exact faithful Z.proj Z.U Z.affine Z.cover π (fun a => chart_zero Z B a (he a) hb)

def allowed (ds : List ℕ) : Prop := ds = [] ∨ ds = [2] ∨ ds = [3] ∨ ds = [2,2]

theorem degree_bound (ds : List ℕ) (hd : ∀ d ∈ ds, 2 ≤ d) :
    (ds.map (fun d => d-1)).sum ≤ 2 ↔ allowed ds := by
  rcases ds with _|⟨i,_|⟨j,_|⟨k,ds⟩⟩⟩
  · simp [allowed]
  · simp [allowed] at *
    omega
  · simp [allowed] at *
    omega
  · simp [allowed] at *
    omega

theorem degree_test (hd : ∀ d ∈ Z.degrees, 2 ≤ d) : excess Z ≤ 2 ↔ allowed Z.degrees := by
  rw [← degree_bound _ hd]
  conv_rhs => rw [← Z.presentation.degreeList,List.map_ofFn,List.sum_ofFn]
  rfl

theorem necessary (hn : 3 ≤ n) (hd : ∀ d ∈ Z.degrees, 2 ≤ d)
    (π : AlgebraicBivector Z.proj) (hπ : π ≠ 0) : allowed Z.degrees := by
  apply (degree_test Z hd).mp
  by_contra! h
  exact hπ (bivector_zero Z hn h π)

end NcCubic.Paper.Adjunction
