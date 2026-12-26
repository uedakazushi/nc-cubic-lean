/- The two cubic equations in arbitrary adapted coordinates.
No smoothness of the fourfold is assumed. -/
module

public import NcCubic.PaperZeroCIFixed
public import NcCubic.JoinSystem

@[expose] public noncomputable section
namespace NcCubic.Paper.Split
open MvPolynomial AlgebraicGeometry CategoryTheory
open BlockRank (Potentials Poly part)
open PlaneGradient (restrict total total_homogeneous)
open ResidualZero (Ternary FixedSmooth initial initial_planes)
open CriticalCover (SmoothPlanes)
open Join (slot)
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Forms := Ternary 2
abbrev Coord := BlockIndex 2 0
abbrev S := MvPolynomial Coord ℂ
abbrev T := MvPolynomial (Fin 3) ℂ
abbrev potentials (g : Forms) := initial 0 g
abbrev equation (g : Forms) := total (potentials g)
def term (g : Forms) (s : Fin 2) : S := rename (slot s) (g s)

variable {g : Forms} (hg : FixedSmooth g)

include hg in
theorem planes : SmoothPlanes (potentials g) := initial_planes 0 hg

theorem term_eq (g : Forms) (s : Fin 2) :
    part (potentials g) s = term g s := by
  rw [part,potentials,initial,rename_rename]
  rfl

theorem plane_eq (g : Forms) (s : Fin 2) :
    DegeneracySupport.planeForm (potentials g) s = term g s := by
  rw [DegeneracySupport.planeForm,potentials,ResidualZero.restrict_initial]
  rfl

theorem equation_eq (g : Forms) : equation g = term g 0 + term g 1 := by
  change ∑ s, part (potentials g) s = _
  simp only [Fin.sum_univ_two,term_eq]

theorem partials (g : Forms) (s : Fin 2) (i : Fin 3) :
    pderiv (slot s i) (equation g) = rename (slot s) (pderiv i (g s)) := by
  rw [← pderiv_rename (Join.slot_inj s)]
  change _ = pderiv _ (term g s)
  rw [← term_eq]
  exact pderiv_block_sum _ s i

theorem dterm (g : Forms) (s : Fin 2) (i : Fin 3) :
    pderiv (slot s i) (term g s) = rename (slot s) (pderiv i (g s)) :=
  pderiv_rename (Join.slot_inj s) _ _

theorem dterm_other (g : Forms) {s t : Fin 2} (h : s ≠ t) (i : Fin 3) :
    pderiv (slot s i) (term g t) = 0 := by
  apply JacobianBlocks.pderiv_rename_of_not_range
  intro j hj
  simp [Join.slot,Ne.symm h] at hj

include hg

theorem ternary_degree (s : Fin 2) : (g s).IsHomogeneous 3 := (hg s).choose

theorem term_degree (s : Fin 2) : (term g s).IsHomogeneous 3 :=
  (ternary_degree hg s).rename_isHomogeneous

theorem degree : (equation g).IsHomogeneous 3 := total_homogeneous _ (planes hg).1

theorem ternary_isolated (s : Fin 2) : HasIsolatedGradientZero (g s) := by
  obtain ⟨hc,hn,hs⟩ := hg s
  exact (Geometry.CanonicalHypersurface.smooth_iff_isolated_gradient (n := 1) _ hc hn).mp hs

theorem ternary_prime (s : Fin 2) : Prime (g s) :=
  CubicLocus.prime_cubic (by simp) (ternary_degree hg s) (ternary_isolated hg s)

theorem curves (s : Fin 2) : Join.Curve (g s) (g s) :=
  ⟨ternary_prime hg s,⟨3,by decide,ternary_degree hg s⟩,dvd_rfl,
    fun e => ((ternary_prime hg s).ne_zero e).elim⟩

theorem isolated : Degeneracy.Isolated (equation g) := by
  intro x hx
  exact (CriticalCover.total_quadrics (planes hg)).2 x (fun i => Fin.elim0 i)
    (fun i => hx (.inl i))

theorem prime : Prime (equation g) :=
  CubicLocus.prime_cubic (by simp [BlockIndex]) (degree hg) (isolated hg)

theorem smooth :
    Smooth (ResidualZero.structureMap
      (Geometry.CanonicalHypersurface.equationIdeal (equation g) (degree hg))) :=
  ResidualZero.total_smooth (planes hg) (isolated hg)

end NcCubic.Paper.Split
