/- Every isomorphism between two smooth complex cubics of dimension
at least three is induced by a linear change of coordinates. -/
module
public import NcCubic.PaperRelativeIsoLinear
public import NcCubic.PaperLinearAction
public import NcCubic.PaperRelativePGLChangeGeometry

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeIso
open AlgebraicGeometry CategoryTheory MvPolynomial Family Geometry LinearAction
open CanonicalHypersurface (embedding)
open RelativePGL
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {F G : Equation (n+1) ℂ} {φ : over F ≅ over G} (hN : 5 ≤ n+1)

include hN in
theorem MatrixOf.unit {M K : Mat (n+1)} (h : MatrixOf φ M) (h' : MatrixOf φ.symm K) :
    IsUnit M := by
  have hid : Represents F 1 (K*M) := by
    intro x hx he
    obtain ⟨hy,hg,hy'⟩ := h x hx he
    obtain ⟨hz,hf,hz'⟩ := h' _ hy hg
    rw [← hy',Iso.symm_hom,← Scheme.Hom.comp_apply,← Over.comp_left,φ.hom_inv_id,
      Over.id_left] at hz'
    rw [← Matrix.mulVec_mulVec]
    exact ⟨hz,(congrArg (embedding F.form F.homogeneous) hz').trans (embedding_point F _ hz hf)⟩
  obtain ⟨u,he⟩ := hid.scalar F (by omega)
  have hu : IsUnit (K*M) := he.symm ▸ (Family.scalar (n+1) u).isUnit
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_mul] at hu
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hu)

include hN in
theorem MatrixOf.cubic {M : GLN (n+1) ℂ} (h : MatrixOf φ M.val) :
    ∃ u : ℂˣ, Change.cubic (M,u) F.form = G.form := by
  have hn : 3 ≤ n+1 := by omega
  let p := aeval (linearForm M.val) G.form
  have hf := (cubic_prime F hn).ne_zero
  have hp : p ≠ 0 := substitution_ne M (cubic_prime G hn).ne_zero
  have hd : p.IsHomogeneous 3 := by
    unfold p
    rw [substitution]
    exact transform_homogeneous G.homogeneous M⁻¹
  obtain ⟨a,ha⟩ := cone_dvd F hn (p := p) fun x hx => by
    by_cases hz : x = 0
    · subst x
      exact Polar.at_origin (by decide) hd
    obtain ⟨_,he,_⟩ := h x hz hx
    exact (substitution_eval M.val G.form x).trans he
  have ha0 := right_ne_zero_of_mul (ha ▸ hp : F.form * a ≠ 0)
  have deg := hd.totalDegree hp
  rw [ha,totalDegree_mul_of_isDomain hf ha0,F.homogeneous.totalDegree hf] at deg
  have hc := totalDegree_eq_zero_iff_eq_C.mp (show a.totalDegree = 0 by omega)
  have nz : constantCoeff a ≠ 0 := fun hz => ha0 (hc.trans ((congrArg C hz).trans (map_zero C)))
  have hv : transform M⁻¹ G.form = C (constantCoeff a) * F.form := by
    rw [← substitution]
    exact ha.trans ((congrArg (F.form * ·) hc).trans (mul_comm _ _))
  have hw := congrArg (transform M) hv
  rw [← AlgHom.comp_apply,← transform_mul,mul_inv_cancel,transform_one,AlgHom.id_apply,
    map_mul,transform_C] at hw
  exact ⟨Units.mk0 _ nz,hw.symm⟩

theorem point_of_change (g : Change (n+1) ℂ) (hg : Change.cubic g F.form = G.form)
    (x : Fin (n+1) → ℂ) (hx : x ≠ 0) (ha : eval x F.form = 0) :
    embedding G.form G.homogeneous (LinearChange.map F G g hg (point F x hx ha)) =
      ambientPoint (g.1.val.mulVec x) (result_ne g.1 hx) := by
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro d p hp
  have hd := (mem_homogeneousSubmodule d _).mp hp
  change LinearChange.pull F G g hg (Ideal.Quotient.mk G.coneIdeal.toIdeal p) ∈
    (point F x hx ha).asHomogeneousIdeal ↔ _
  rw [LinearChange.pull_mk,mem_point _ _ _ _ (transform_homogeneous hd g.1⁻¹),
    mem_ambientPoint _ _ hd,← substitution,substitution_eval]

include hN in
theorem MatrixOf.ext (g : Change (n+1) ℂ) (hg : Change.cubic g F.form = G.form)
    (h : MatrixOf φ g.1.val) :
    LinearChange.overIso F G g hg = φ := by
  have hn : 2 ≤ n+1 := by omega
  have : Smooth (structureMap F) := LinearAction.smooth F hn
  have : Smooth (structureMap G) := LinearAction.smooth G hn
  have : IsReduced F.hypersurface := reduced F hn
  have : IsSeparated (structureMap G) := separated G
  have : LocallyOfFiniteType (LinearChange.map F G g hg ≫ structureMap G) := by
    rw [LinearChange.map_base]
    infer_instance
  apply Iso.ext
  apply Over.OverMorphism.ext
  change LinearChange.map F G g hg = φ.hom.left
  apply ext_of_apply_eq (structureMap G) Set.univ isClosed_univ.isLocallyClosed dense_univ _
    ((LinearChange.map_base F G g hg).trans (Over.w φ.hom).symm)
  intro p _ hp
  obtain ⟨x,hx,he,rfl⟩ := closed_point F p hp
  obtain ⟨hy,hg',hv⟩ := h x hx he
  apply (embedding G.form G.homogeneous).isClosedEmbedding.injective
  exact (point_of_change g hg x hx he).trans
    ((congrArg (embedding G.form G.homogeneous) hv).trans (embedding_point G _ hy hg')).symm

include hN in
theorem exists_change (φ : over F ≅ over G) :
    ∃ (g : Change (n+1) ℂ) (hg : Change.cubic g F.form = G.form),
      LinearChange.overIso F G g hg = φ := by
  obtain ⟨M,hM⟩ := matrix_exists φ hN
  obtain ⟨K,hK⟩ := matrix_exists φ.symm hN
  obtain ⟨u,hu⟩ := hM.unit hN hK
  subst M
  obtain ⟨a,ha⟩ := hM.cubic hN
  exact ⟨(u,a),ha,hM.ext hN _ ha⟩

end NcCubic.Paper.RelativeIso
