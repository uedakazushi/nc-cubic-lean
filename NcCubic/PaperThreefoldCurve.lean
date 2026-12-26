/- Identification of the elliptic component of the zero scheme, as
a closed subscheme over the specified ambient projective space. -/
module
public import NcCubic.PaperThreefoldEquation
public import NcCubic.PaperEllipticCurves
public import NcCubic.PaperZeroCIIdeal

@[expose] public noncomputable section
namespace NcCubic.Paper.Threefold
open MvPolynomial AlgebraicGeometry CategoryTheory HomogeneousLocalization
open Geometry.CanonicalHypersurface BlockRank Degeneracy DegeneracySupport
open Stacks.HomogeneousIdeal Stacks.ProjQuotientChartIdeal
open Stacks.AlgebraicGeometry.HomogeneousAwayMap
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev E := elliptic planes 0
abbrev E₀ := Geometry.CanonicalHypersurface.scheme plane plane_degree
abbrev planeIdeal := Geometry.CanonicalHypersurface.equationIdeal plane plane_degree
abbrev ambient := Degeneracy.grading 1 2

def embeddingCoordinates : BI → CubicPolynomial 3 := Sum.elim (fun p => X p.2) 0

def toPlane : ambient →+*ᵍ homogeneousSubmodule (Fin 3) ℂ where
  toRingHom := (aeval embeddingCoordinates (R := ℂ)).toRingHom
  map_mem := by
    intro n p hp
    have hg : ∀ i, (embeddingCoordinates i).IsHomogeneous 1 := by
      rintro (i | j)
      · exact isHomogeneous_X ℂ _
      · exact isHomogeneous_zero _ _ _
    have hh := IsHomogeneous.aeval hp _ hg
    rw [one_mul] at hh
    exact hh

def extend : CubicPolynomial 3 →ₐ[ℂ] Poly 1 2 := rename (fun i => .inl (0,i))

theorem toPlane_X (a : BI) : toPlane (X a) = embeddingCoordinates a := aeval_X _ _
theorem toPlane_C (c : ℂ) : toPlane (C c) = C c := by
  change aeval embeddingCoordinates (C c) = _
  simp

theorem toPlane_extend (p : CubicPolynomial 3) : toPlane (extend p) = p := by
  have he : (aeval embeddingCoordinates).comp extend = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [extend,embeddingCoordinates]
  exact DFunLike.congr_fun he p

def ellipticMap := (quotientMk planeIdeal).comp toPlane
def curveIdeal := HomogeneousIdeal.comap toPlane planeIdeal

theorem onto : Function.Surjective ellipticMap := by
  intro b
  obtain ⟨p,rfl⟩ := surjective_quotientMk planeIdeal b
  exact ⟨extend p,by rw [ellipticMap,GradedRingHom.comp_apply,toPlane_extend]⟩

def immersion : E₀ ⟶ space 1 2 :=
  Proj.map ellipticMap (Proj.irrelevant_le_map_of_surjective _ onto)

instance : IsClosedImmersion immersion :=
  Proj.isClosedImmersion_map_of_surjective _ onto

theorem curve_ideal_iff {B : Type} [CommRing B] (φ : Poly 1 2 →+* B) :
    curveIdeal.toIdeal ≤ RingHom.ker φ ↔
      CenterZero (coords φ) ∧ φ (planeForm potentials 0) = 0 := by
  rw [curveIdeal,HomogeneousIdeal.toIdeal_comap,planeForm,plane_eq]
  constructor
  · intro h
    constructor
    · intro j
      apply h
      rw [Ideal.mem_comap,toPlane_X]
      exact zero_mem _
    · apply h
      change toPlane (extend plane) ∈ Ideal.span ({plane} : Set (CubicPolynomial 3))
      rw [toPlane_extend]
      exact Ideal.mem_span_singleton_self _
  · rintro ⟨hu,hp⟩
    have he : (φ.comp extend.toRingHom).comp (toPlane : Poly 1 2 →+* CubicPolynomial 3) = φ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [extend,toPlane_C]
      · rintro (⟨s,i⟩|j)
        · obtain rfl := Fin.eq_zero s
          simp [extend,toPlane_X,embeddingCoordinates]
        · have hx : φ (X (.inr j)) = 0 := hu j
          simp [extend,toPlane_X,embeddingCoordinates,hx]
    have hp' : Ideal.span ({plane} : Set (CubicPolynomial 3)) ≤
        RingHom.ker (φ.comp extend.toRingHom) :=
      (Ideal.span_singleton_le_iff_mem _).mpr hp
    rw [← he,← RingHom.comap_ker]
    exact Ideal.comap_mono hp'

theorem curve_ker : (CriticalCover.embedding curveIdeal).ker = E := by
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top chart Degeneracy.cover
  intro a
  apply eq_of_forall_ge_iff
  intro B
  rw [Split.ker_chart,curve_ideal_iff,E,chart_elliptic]
  exact ⟨fun h => ⟨h.1,fun t ht => (ht (Fin.eq_zero t)).elim,
    (radial_iff planes _ h.1 _).mpr h.2⟩,
    fun h => ⟨h.1,(radial_iff planes _ h.1 _).mp h.2.2⟩⟩

theorem near_ker (a : BI) (z : Away ambient (X a)) :
    (immersion.app (chart a).1).hom ((Proj.awayToSection ambient (X a)).hom z) = 0 ↔
    ((CriticalCover.embedding curveIdeal).app (chart a).1).hom
      ((Proj.awayToSection ambient (X a)).hom z) = 0 := by
  obtain ⟨n,b,hb,rfl⟩ := Away.mk_surjective ambient (isHomogeneous_X ℂ a) z
  change _ ∈ RingHom.ker ((Proj.map ellipticMap _).app (Proj.basicOpen ambient (X a))).hom ↔
    _ ∈ RingHom.ker ((Proj.map (quotientMk curveIdeal) _).app (Proj.basicOpen ambient (X a))).hom
  rw [awayToSection_mem_ker_app_projMap_iff _ _ (isHomogeneous_X ℂ a) Nat.one_pos,
    awayToSection_mem_ker_app_projMap_iff _ _ (isHomogeneous_X ℂ a) Nat.one_pos,
    awayMk_mem_ker_awayMap_iff ellipticMap (isHomogeneous_X ℂ a) n b hb,
    awayMk_mem_ker_awayMap_iff (quotientMk curveIdeal) (isHomogeneous_X ℂ a) n b hb]
  apply exists_congr
  intro j
  change Ideal.Quotient.mk planeIdeal.toIdeal (toPlane (X a ^ j * b)) = 0 ↔
    Ideal.Quotient.mk curveIdeal.toIdeal (X a ^ j * b) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem]
  rfl

theorem immersion_ker : immersion.ker = E := by
  rw [← curve_ker]
  exact le_antisymm
    (ker_le_ker_of_app_awayMk ambient _ _ X (fun _ => 1) (fun a => isHomogeneous_X ℂ a)
      (fun _ => Nat.one_pos) Degeneracy.cover fun a z => (near_ker a z).mp)
    (ker_le_ker_of_app_awayMk ambient _ _ X (fun _ => 1) (fun a => isHomogeneous_X ℂ a)
      (fun _ => Nat.one_pos) Degeneracy.cover fun a z => (near_ker a z).mpr)

theorem elliptic_component : ∃ e : E₀ ≅ E.subscheme, e.hom ≫ E.subschemeι = immersion :=
  Split.closed_iso immersion E immersion_ker

end NcCubic.Paper.Threefold
