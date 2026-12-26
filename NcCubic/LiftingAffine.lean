/- Work with honest sections on every closed subscheme. A local
representative is an ordinary section on the ambient open set. -/
module
public import NcCubic.LiftingSections
public import NcCubic.LiftingDerivation

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open AlgebraicGeometry CategoryTheory Opposite
open Geometry.AffineSmoothness
variable {X : Scheme} {I : X.IdealSheafData}

abbrev Sec (I : X.IdealSheafData) := Γ(I.subscheme,⊤)

def Rep (I : X.IdealSheafData) (s : Sec I) {U : X.Opens} (a : Γ(X,U)) : Prop :=
  I.subschemeι.app U a = atOpen (I.subschemeι ⁻¹ᵁ U) s

theorem Rep.restrict {s : Sec I} {U V : X.Opens} {a : Γ(X,U)}
    (ha : Rep I s a) (h : V ≤ U) : Rep I s (res h a) := by
  unfold Rep at *
  rw [← res_pull,ha,res_atOpen]

theorem lift_sec (I : X.IdealSheafData) (s : Sec I) (U : X.affineOpens) :
    ∃ a : Γ(X,U.1), Rep I s a := I.subschemeι_app_surjective U _

theorem pull_eq (I : X.IdealSheafData) (U : X.affineOpens) (a b : Γ(X,U.1)) :
    I.subschemeι.app U.1 a = I.subschemeι.app U.1 b ↔ a - b ∈ I.ideal U := by
  rw [← I.ker_subschemeι_app U]
  exact (RingHom.sub_mem_ker_iff _).symm

theorem Rep.diff {s : Sec I} {U : X.affineOpens} {a b : Γ(X,U.1)}
    (ha : Rep I s a) (hb : Rep I s b) : a-b ∈ I.ideal U :=
  (pull_eq I U a b).mp (ha.trans hb.symm)

theorem cover (I : X.IdealSheafData) :
    (⨆ U : X.affineOpens, I.subschemeι ⁻¹ᵁ U.1) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨_,⟨V,hV,rfl⟩,hx,_⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show I.subschemeι x ∈ (⊤ : X.Opens) from trivial) (⊤ : X.Opens).isOpen
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V,hV⟩,hx⟩

theorem rep_ext {s t : Sec I} (h : ∀ U : X.affineOpens,
    ∃ a : Γ(X,U.1), Rep I s a ∧ Rep I t a) : s = t := by
  apply section_ext _ (cover I)
  intro U
  obtain ⟨a,ha,hb⟩ := h U
  exact ha.symm.trans hb

theorem glue_rep [X.IsSeparated] {I J : X.IdealSheafData} (s : Sec I)
    (D : ∀ U : X.Opens, Γ(X,U) → Γ(X,U))
    (hc : ∀ {U V : X.Opens} (h : V ≤ U) (a : Γ(X,U)), res h (D U a) = D V (res h a))
    (he : ∀ (U : X.affineOpens) (a b : Γ(X,U.1)),
      a - b ∈ I.ideal U → D U.1 a - D U.1 b ∈ J.ideal U) :
    ∃ t : Sec J, ∀ (U : X.affineOpens) (a : Γ(X,U.1)), Rep I s a → Rep J t (D U.1 a) := by
  choose a ha using lift_sec I s
  have h : ∀ U V : X.affineOpens,
      res (show (J.subschemeι ⁻¹ᵁ U.1) ⊓ (J.subschemeι ⁻¹ᵁ V.1) ≤ _ from inf_le_left)
        (J.subschemeι.app U.1 (D U.1 (a U))) =
      res inf_le_right (J.subschemeι.app V.1 (D V.1 (a V))) := by
    intro U V
    let W : X.affineOpens := ⟨_,U.2.inf V.2⟩
    let l : W.1 ≤ U.1 := inf_le_left
    let r : W.1 ≤ V.1 := inf_le_right
    refine (res_pull J.subschemeι l _).trans (Eq.trans ?_ (res_pull J.subschemeι r _).symm)
    rw [hc,hc]
    exact (pull_eq J W _ _).mpr (he W _ _
      (Rep.diff (U := W) ((ha U).restrict l) ((ha V).restrict r)))
  obtain ⟨t,ht,_⟩ := glue _ (cover J) (fun U => J.subschemeι.app U.1 (D U.1 (a U))) h
  refine ⟨t,fun U b hb => ?_⟩
  exact ((pull_eq J U _ _).mpr (he U _ _ (hb.diff (ha U)))).trans (ht U).symm

theorem descend [X.IsSeparated] (s : Sec I) {J : X.IdealSheafData} (h : I ≤ J) :
    ∃ t : Sec J, ∀ (U : X.affineOpens) (a : Γ(X,U.1)), Rep I s a → Rep J t a :=
  glue_rep s (fun _ => id) (fun _ _ => rfl) fun U _ _ hm => h U hm

theorem derivative [X.IsSeparated] (I : X.IdealSheafData) {q : ℕ} (s : Sec (I^(q+1)))
    [∀ U : X.Opens, Algebra ℂ Γ(X,U)] (D : ∀ U : X.Opens, Derivation ℂ Γ(X,U) Γ(X,U))
    (hc : ∀ {U V : X.Opens} (h : V ≤ U) (a : Γ(X,U)), res h (D U a) = D V (res h a)) :
    ∃ t : Sec (I^q), ∀ (U : X.affineOpens) (a : Γ(X,U.1)),
      Rep (I^(q+1)) s a → Rep (I^q) t (D U.1 a) := by
  apply glue_rep s (fun U => D U) hc
  intro U a b hm
  rw [← map_sub]
  exact deriv_mem (D U.1) (I := I.ideal U) hm

end NcCubic.Paper.Lifting
