/- A-v66, prop:pg-casimir. The genuine ideal sheaf of V(G), including the
bracket stability test on arbitrary opens of projective space. -/
module
public import NcCubic.PaperCasimirLocal
public import NcCubic.Geometry.HypersurfaceBasis
public import NcCubic.Geometry.HomogeneousSectionNaturality
public import StacksFrontier.AlgebraicGeometry.ProjSaturation.IdealOfClosedSubscheme

@[expose] public noncomputable section
namespace NcCubic.Paper.Casimir
open Geometry AlgebraicGeometry CategoryTheory MvPolynomial
open AlgebraicGeometry.ProjectiveSpectrum.Proj
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n d : ℕ}

theorem twistInvertible (n d : ℕ) :
    SheafOfModules.IsInvertible (ProjectiveAmbient n).sheaf.obj
      (ProjectiveAmbient n).ringCatSheaf.property
      (twistingSheafModule (homogeneousSubmodule (Fin (n+1)) ℂ) (d : ℤ)) := by
  have he := algebraicGeometry_isInvertible_twistingSheaf_of_cover
    (homogeneousSubmodule (Fin (n+1)) ℂ) (fun i => X i) 1 (isHomogeneous_X ℂ)
    (Stacks.ProjectiveChart.iSup_basicOpen_X_eq_top ℂ n) d
  rw [show d • (1 : ℕ) = d by simp] at he
  exact he

/-- The ideal sheaf cut out by G as a section of the genuine twisting
sheaf 𝒪(d) on ℙⁿ. No choice of a closed immersion enters this definition. -/
def hypersurface (G : CubicPolynomial (n+1)) (hG : G.IsHomogeneous d) :
    (ProjectiveAmbient n).IdealSheafData :=
  let := twistInvertible n d
  zeroScheme (ProjectiveAmbient n)
    (twistingSheafModule (homogeneousSubmodule (Fin (n+1)) ℂ) (d : ℤ))
    (degreeSection (homogeneousSubmodule (Fin (n+1)) ℂ) d ⟨G,hG⟩)

/-- Poisson stability means ideal membership on the full structure sheaf.
The ambient bracket is skew, so testing one argument suffices. -/
def Stable (F : CubicPolynomial (n+1)) (P : Trivector (n+1)) (hF : F.IsHomogeneous 3)
    (I : (ProjectiveAmbient n).IdealSheafData) : Prop :=
  ∀ (U : (ProjectiveAmbient n).Opens) (a b : Γ(ProjectiveAmbient n,U)),
    (I.subschemeι.app U).hom b = 0 →
      (I.subschemeι.app U).hom ((contractionProjectiveBracket F P hF).bracket U a b) = 0

theorem chart_kernel (G : CubicPolynomial (n+1)) (hG : G.IsHomogeneous d)
    (i : Fin (n+1)) :
    RingHom.ker ((hypersurface G hG).subschemeι.app
      (Proj.basicOpen (homogeneousSubmodule (Fin (n+1)) ℂ) (X i))).hom =
    Ideal.span {homogeneousSectionsEquiv (isHomogeneous_X ℂ i) Nat.one_pos (equation G hG i)} := by
  let := twistInvertible n d
  have hh : d • (1 : ℕ) = d := by simp
  have hm : G ∈ homogeneousSubmodule (Fin (n+1)) ℂ (d • 1) := by rw [hh]; exact hG
  rw [← Scheme.Hom.ker_apply (hypersurface G hG).subschemeι
    ⟨_,Proj.isAffineOpen_basicOpen _ _ (isHomogeneous_X ℂ i) Nat.one_pos⟩, Scheme.IdealSheafData.ker_subschemeι]
  exact zeroScheme_degreeSection_ideal_basicOpen_of_degree_eq
    (homogeneousSubmodule (Fin (n+1)) ℂ) (isHomogeneous_X ℂ i) Nat.one_pos d hh ⟨G,hG⟩ hm

theorem refinement_kernel (G : CubicPolynomial (n+1)) (hG : G.IsHomogeneous d)
    (i : Fin (n+1)) {g h : CubicPolynomial (n+1)} {e : ℕ}
    (hg : g.IsHomogeneous e) (hx : h = X i*g) :
    RingHom.ker ((hypersurface G hG).subschemeι.app
      (Proj.basicOpen (homogeneousSubmodule (Fin (n+1)) ℂ) h)).hom =
      Ideal.span {(homogeneousSectionsEquiv (d:=1+e)
        (by rw [hx]; exact (isHomogeneous_X ℂ i).mul hg) (by omega)
        (refinedEquation G hG i hg hx))} := by
  let 𝒜 := homogeneousSubmodule (Fin (n+1)) ℂ
  have hh : h.IsHomogeneous (1+e) := by rw [hx]; exact (isHomogeneous_X ℂ i).mul hg
  have hle : Proj.basicOpen 𝒜 h ≤ Proj.basicOpen 𝒜 (X i) := by
    rw [hx,Proj.basicOpen_mul]
    exact inf_le_left
  have hm := (hypersurface G hG).subschemeι.ker.map_ideal
    (U:=⟨Proj.basicOpen 𝒜 h,Proj.isAffineOpen_basicOpen 𝒜 h hh (by omega)⟩)
    (V:=⟨Proj.basicOpen 𝒜 (X i),Proj.isAffineOpen_basicOpen _ _ (isHomogeneous_X ℂ i) Nat.one_pos⟩) hle
  rw [Scheme.Hom.ker_apply,Scheme.Hom.ker_apply,chart_kernel G hG i,
    Ideal.map_span,Set.image_singleton] at hm
  rw [← hm]
  congr 2
  exact (HomogeneousSections.equiv_restrict Nat.one_pos (isHomogeneous_X ℂ i) hg hx
    (equation G hG i)).symm

/-- The chart kernel criterion on every homogeneous refinement. -/
theorem stable_refinement_of_central
    (F : CubicPolynomial (n+1)) (P : Trivector (n+1)) (hF : F.IsHomogeneous 3)
    (G : CubicPolynomial (n+1)) (hG : G.IsHomogeneous d) (hc : Central F P G)
    (s : ProjectiveRefinementIndex n) (a b : Γ(ProjectiveAmbient n,projectiveRefinementOpen s))
    (hb : ((hypersurface G hG).subschemeι.app (projectiveRefinementOpen s)).hom b = 0) :
    ((hypersurface G hG).subschemeι.app (projectiveRefinementOpen s)).hom
      ((contractionProjectiveBracket F P hF).bracket (projectiveRefinementOpen s) a b) = 0 := by
  rcases s with ⟨i,e,g,hg⟩
  let hh := (isHomogeneous_X ℂ i).mul hg
  let E := homogeneousSectionsEquiv hh (show 0 < 1+e by omega)
  obtain ⟨x,rfl⟩ := E.surjective a
  obtain ⟨y,rfl⟩ := E.surjective b
  apply RingHom.mem_ker.mp
  replace hb := RingHom.mem_ker.mpr hb
  unfold projectiveRefinementOpen at hb ⊢
  rw [refinement_kernel G hG i hg rfl,Ideal.mem_span_singleton] at hb ⊢
  obtain ⟨z,hz⟩ := hb
  have hy : refinedEquation G hG i hg rfl ∣ y := by
    refine ⟨E.symm z, E.injective ?_⟩
    rw [map_mul,RingEquiv.apply_symm_apply]
    exact hz
  obtain ⟨w,hw⟩ := refinedEquation_stable (contractionCoefficients F P)
    (contractionCoefficients_isHomogeneous F P hF) (contraction_skew F P) G hG hc i hg rfl x y hy
  rw [contractionProjectiveBracket, ambientProjectiveBracket_basic _ _ (by omega) hh,
    HomogeneousSections.bracket_equiv]
  exact ⟨E w,by simpa only [map_mul,E] using congrArg E hw⟩

private theorem cover (U : (ProjectiveAmbient n).Opens) :
    U ≤ ⨆ s : {s : ProjectiveRefinementIndex n // projectiveRefinementOpen s ≤ U},
      projectiveRefinementOpen s.val :=
  subschemeRefinementOpen_cover (𝟙 (ProjectiveAmbient n)) U

/-- Ideal stability on arbitrary opens follows by restriction to the
homogeneous refinements lying inside the given ambient open. -/
theorem stable_of_central
    (F : CubicPolynomial (n+1)) (P : Trivector (n+1)) (hF : F.IsHomogeneous 3)
    (G : CubicPolynomial (n+1)) (hG : G.IsHomogeneous d) (hc : Central F P G) :
    Stable F P hF (hypersurface G hG) := by
  intro U a b hb
  let I := hypersurface G hG
  let Z := I.subscheme
  let ι := I.subschemeι
  let S := {s : ProjectiveRefinementIndex n // projectiveRefinementOpen s ≤ U}
  let W := fun s : S => ι ⁻¹ᵁ projectiveRefinementOpen s.val
  have hle (s : S) : W s ≤ ι ⁻¹ᵁ U := fun _ hx => s.property hx
  have hcov : ι ⁻¹ᵁ U ≤ ⨆ s : S, W s := by
    intro z hz
    obtain ⟨s,hs⟩ := TopologicalSpace.Opens.mem_iSup.mp (cover U (show ι z ∈ U from hz))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨s,hs⟩
  apply Z.sheaf.eq_of_locally_eq' W (ι ⁻¹ᵁ U) (fun s => homOfLE (hle s)) hcov
  intro s
  let r := (ProjectiveAmbient n).presheaf.map (homOfLE s.property).op
  have hmap (x : Γ(ProjectiveAmbient n,U)) :
      (Z.presheaf.map (homOfLE (hle s)).op) ((ι.app U).hom x) =
      (ι.app (projectiveRefinementOpen s.val)).hom (r x) :=
    (congrArg (fun φ => φ.hom x) (ι.naturality (homOfLE s.property).op)).symm
  have hb' : (ι.app (projectiveRefinementOpen s.val)).hom (r b) = 0 := by
    rw [← hmap]
    exact (congrArg (Z.presheaf.map (homOfLE (hle s)).op).hom hb).trans (map_zero _)
  change (Z.presheaf.map (homOfLE (hle s)).op)
    ((ι.app U).hom ((contractionProjectiveBracket F P hF).bracket U a b)) =
    (Z.presheaf.map (homOfLE (hle s)).op) 0
  rw [hmap, map_zero]
  unfold r
  rw [(contractionProjectiveBracket F P hF).restrict]
  exact stable_refinement_of_central F P hF G hG hc s.val _ _ hb'

/-- Testing stability on the ordinary degree-zero coordinate rings gives
tangency modulo the radial field. -/
theorem tangency_of_stable
    (F : CubicPolynomial (n+1)) (P : Trivector (n+1)) (hF : F.IsHomogeneous 3)
    (G : CubicPolynomial (n+1)) (hG : G.IsHomogeneous d)
    (hst : Stable F P hF (hypersurface G hG)) :
    ∀ i j, G ∣ eulerWedge1 (gradientContract2 G (contractionCoefficients F P)) i j := by
  apply tangency_of_chart_stability _ (contraction_skew F P) G hG
  intro i j
  let e := homogeneousSectionsEquiv (isHomogeneous_X ℂ i) Nat.one_pos
  let U := Proj.basicOpen (homogeneousSubmodule (Fin (n+1)) ℂ) (X i)
  let eq := equation G hG i
  let r := equation (X j) (isHomogeneous_X ℂ j) i
  have hm : ((hypersurface G hG).subschemeι.app U).hom (e eq) = 0 := by
    apply RingHom.mem_ker.mp
    rw [chart_kernel G hG i]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hs := RingHom.mem_ker.mpr (hst U (e r) (e eq) hm)
  rw [chart_kernel G hG i,Ideal.mem_span_singleton,contractionProjectiveBracket,
    ambientProjectiveBracket_basic _ _ Nat.one_pos (isHomogeneous_X ℂ i),
    HomogeneousSections.bracket_equiv, HomogeneousBasic.bracket_skew _ _ (contraction_skew F P),
    map_neg, dvd_neg] at hs
  obtain ⟨z,hz⟩ := hs
  have he : HomogeneousBasic.bracket (contractionCoefficients F P)
      (contractionCoefficients_isHomogeneous F P hF) Nat.one_pos (isHomogeneous_X ℂ i)
      eq r = eq * e.symm z := by
    apply e.injective
    rw [map_mul,RingEquiv.apply_symm_apply]
    exact hz
  refine ⟨(e.symm z).val,?_⟩
  have hv := congrArg HomogeneousLocalization.val he
  rw [HomogeneousBasic.bracket_val, HomogeneousLocalization.val_mul] at hv
  exact hv

/-- The statement is valid independently of Jacobi, so in particular for
the projectivization of any Poisson contraction in the paper. -/
theorem stable_iff_central
    (F : CubicPolynomial (n+1)) (P : Trivector (n+1))
    (hF0 : F ≠ 0) (hF : F.IsHomogeneous 3) (hgrad : HasIsolatedGradientZero F)
    (G : CubicPolynomial (n+1)) (hG : G.IsHomogeneous d) (hirr : Irreducible G) :
    Stable F P hF (hypersurface G hG) ↔ Central F P G :=
  ⟨fun h => central_of_tangency F P hF0 hF hgrad G hG hirr
    (tangency_of_stable F P hF G hG h), stable_of_central F P hF G hG⟩

end NcCubic.Paper.Casimir
