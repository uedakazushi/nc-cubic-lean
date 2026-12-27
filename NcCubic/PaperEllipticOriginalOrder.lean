/- The two smooth plane cubics embedded in the given hypersurface,
and the exact transverse order of its Pfaffian ideal at every prime
along either curve, in the local rings of the hypersurface itself. -/
module
public import NcCubic.PaperEllipticOriginalChart

@[expose] public noncomputable section
namespace NcCubic.Paper.Split.Original
open AlgebraicGeometry CategoryTheory MvPolynomial
open Degeneracy (space chart sections normalize)
open ResidualZero (FixedSmooth)
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Z : Scheme} (r : Z ⟶ space 2 0) [IsClosedImmersion r]
    {g : Forms} (hg : FixedSmooth g) (hr : r.ker = H hg)
    (I : Z.IdealSheafData) (hi : (I.subschemeι ≫ r).ker = D hg)
    (s : Fin 2) (a : Coord)

def curve : (E hg s).subscheme ⟶ Z :=
  IsClosedImmersion.lift r (E hg s).subschemeι (by
    rw [hr,Scheme.IdealSheafData.ker_subschemeι]
    exact (show H hg ≤ rankIdeal hg 0 from le_sup_left).trans
      ((zero_eq hg).le.trans (iInf_le _ s)))

@[reassoc]
theorem curve_comp : curve r hg hr s ≫ r = (E hg s).subschemeι :=
  IsClosedImmersion.lift_fac _ _ _

instance : IsClosedImmersion (curve r hg hr s) := by
  have : IsClosedImmersion (curve r hg hr s ≫ r) := by rw [curve_comp]; infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion _ r

theorem curve_comap : ((curve r hg hr s).ker.ideal (openAt r a)).comap (restrict r a) =
    (E hg s).ideal (chart a) := by
  trans (curve r hg hr s ≫ r).ker.ideal (chart a)
  · rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.ideal_map_of_isAffineHom]
    rfl
  · rw [curve_comp,Scheme.IdealSheafData.ker_subschemeι]

theorem curve_ideal : (curve r hg hr s).ker.ideal (openAt r a) =
    ((E hg s).ideal (chart a)).map (restrict r a) := by
  rw [← curve_comap r hg hr,Ideal.map_comap_of_surjective _ (restrict_surjective r a)]

theorem zero_pair_on (hz : (I.subschemeι ≫ r).ker = rankIdeal hg 0) :
    I = (curve r hg hr 0).ker ⊓ (curve r hg hr 1).ker := by
  have htop : (⨆ a, (openAt r a).1) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a,ha⟩ := Stacks.ProjectiveSpace.exists_mem_basicOpen_X (r x)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a,ha⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top (openAt r) htop
  intro u
  apply Ideal.comap_injective_of_surjective _ (restrict_surjective r u)
  rw [← image_ideal,hz,zero_pair]
  simp only [Scheme.IdealSheafData.ideal_inf,Pi.inf_apply,Ideal.comap_inf]
  rw [curve_comap r hg hr 0,curve_comap r hg hr 1]

def OrderThree : Prop :=
  ∀ (a : Coord) (q : Ideal (A r a)) [q.IsPrime],
    (curve r hg hr s).ker.ideal (openAt r a) ≤ q →
    let φ := algebraMap (A r a) (Localization.AtPrime q)
    let J := (I.ideal (openAt r a)).map φ
    let L := ((curve r hg hr s).ker.ideal (openAt r a)).map φ
    J ≤ L ^ 3 ∧ ¬ J ≤ L ^ 4

include hi in
theorem order_three : OrderThree r hg hr I s := by
  obtain ⟨t,hst⟩ := exists_ne s
  intro u q _ hq
  rw [curve_ideal] at hq
  dsimp only
  simp only [curve_ideal r hg hr s,← Ideal.map_pow]
  constructor
  · rw [chart_ideal r hg I hi]
    apply Ideal.map_mono
    have h := Ideal.map_mono (f := restrict r u) (third_chart u hg hst.symm)
    rw [Ideal.map_sup,← restrict_ker r hg hr,(Ideal.map_eq_bot_iff_le_ker _).mpr le_rfl,
      bot_sup_eq] at h
    exact h
  · intro h
    have ht : value r u (term g t) ∈ I.ideal (openAt r u) := by
      rw [principal r hg hr I hi u t]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨d,hd,hdm⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl
      (Localization.AtPrime q) _ _).mp (h (Ideal.mem_map_of_mem _ ht))
    obtain ⟨v,rfl⟩ := restrict_surjective r u d
    apply not_fourth u hg hst.symm (q.comap (restrict r u)) (Ideal.map_le_iff_le_comap.mp hq) v hd
    rw [sup_comm,← restrict_ker r hg hr,
      ← Ideal.comap_map_of_surjective' _ (restrict_surjective r u),Ideal.mem_comap,map_mul]
    exact hdm

end NcCubic.Paper.Split.Original
