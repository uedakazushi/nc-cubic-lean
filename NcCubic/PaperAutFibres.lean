/- Fibrewise identification for the automorphism functor. For each
fixed automorphism over the complex numbers, its equality locus with
a family on closed fibres is cut out by closed conditions. -/
module
public import NcCubic.PaperAutConstant
public import NcCubic.PaperAutClopen
public import NcCubic.PaperAutRigidity

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut.Constant
open AlgebraicGeometry CategoryTheory Family
open CommRingCat (ofHom)
open ProjectiveAut (group constant constant_comp constant_eval)
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (F : Equation (n+1) ℂ) {A B : Type}
  [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

abbrev Point := {p : Spec (CommRingCat.of ℂ) ⟶ F.hypersurface // p ≫ projection F = 𝟙 _}

def constantPoint (A : Type) [CommRing A] [Algebra ℂ A] (p : Point F) :
    Spec (CommRingCat.of A) ⟶ (source F A).hypersurface :=
  (square F A).lift (toComplex A ≫ p.val) (𝟙 _) (by rw [Category.assoc,p.property,
    Category.comp_id,Category.id_comp])

theorem constantPoint_proj (A : Type) [CommRing A] [Algebra ℂ A] (p : Point F) :
    constantPoint F A p ≫ proj F A = toComplex A ≫ p.val :=
  (square F A).lift_fst _ _ _

theorem constantPoint_projection (A : Type) [CommRing A] [Algebra ℂ A] (p : Point F) :
    constantPoint F A p ≫ projection (source F A) = 𝟙 _ :=
  (square F A).lift_snd _ _ _

theorem spec_toComplex (e : A →ₐ[ℂ] ℂ) :
    Spec.map (ofHom e.toRingHom) ≫ toComplex A = 𝟙 _ := by
  rw [toComplex,← Spec.map_comp]
  exact (congrArg Spec.map (show ofHom (algebraMap ℂ A) ≫ ofHom e.toRingHom = 𝟙 _ from
    CommRingCat.hom_ext e.comp_algebraMap)).trans (Spec.map_id _)

theorem constantPoint_fibre (p : Point F) (e : A →ₐ[ℂ] ℂ) :
    Spec.map (ofHom e.toRingHom) ≫ constantPoint F A p = p.val ≫ fibre F e := by
  apply (square F A).hom_ext
  · rw [Category.assoc,constantPoint_proj,← Category.assoc,spec_toComplex,Category.id_comp,
      Category.assoc,fibre_proj,Category.comp_id]
  · rw [Category.assoc,constantPoint_projection,Category.comp_id,Category.assoc,transport_projection,
      ← Category.assoc,p.property,Category.id_comp]

def locus (φ : aut F A) (ψ : Aut (over F)) : Set (PrimeSpectrum A) :=
  ⋂ p : Point F, (constantPoint F A p ≫ arrow (source F A) φ ≫ proj F A) ⁻¹'
    {((p.val ≫ arrow F ψ) (IsLocalRing.closedPoint ℂ))}

theorem locus_closed (hN : 2 ≤ n+1) (φ : aut F A) (ψ : Aut (over F)) :
    IsClosed (locus F φ ψ) := by
  have : Smooth (projection F) := LinearAction.smooth F hN
  apply isClosed_iInter
  intro p
  have hc : IsClosed {(p.val ≫ arrow F ψ) (IsLocalRing.closedPoint ℂ)} :=
    (pointEquivClosedPoint (projection F)
      ⟨p.val ≫ arrow F ψ,by rw [Category.assoc,arrow_projection,p.property]⟩).property
  exact hc.preimage (Scheme.Hom.continuous _)

theorem point_evaluation (φ : aut F A) (e : A →ₐ[ℂ] ℂ) (p : Point F) :
    Spec.map (ofHom e.toRingHom) ≫ constantPoint F A p ≫ arrow (source F A) φ ≫ proj F A =
      p.val ≫ arrow F (specialize F e φ) := by
  rw [← Category.assoc,constantPoint_fibre,Category.assoc,
    ← Category.assoc _ _ (proj F A),← change_transport,Category.assoc,fibre_proj,Category.comp_id]

theorem point_ext (hN : 2 ≤ n+1) {φ ψ : Aut (over F)}
    (h : ∀ p : Point F, (p.val ≫ arrow F φ) (IsLocalRing.closedPoint ℂ) =
      (p.val ≫ arrow F ψ) (IsLocalRing.closedPoint ℂ)) : φ = ψ := by
  have : Smooth (projection F) := LinearAction.smooth F hN
  have : IsSeparated (projection F) := LinearAction.separated F
  have : IsReduced F.hypersurface := LinearAction.reduced F hN
  have : LocallyOfFiniteType (arrow F φ ≫ projection F) := by rw [arrow_projection]; infer_instance
  apply arrow_injective F
  apply ext_of_apply_eq (projection F) Set.univ isClosed_univ.isLocallyClosed dense_univ _
    ((arrow_projection F φ).trans (arrow_projection F ψ).symm)
  intro x _ hx
  have he := h ⟨pointOfClosedPoint (projection F) x hx,pointOfClosedPoint_comp _ _ _⟩
  simpa only [Scheme.Hom.comp_apply,pointOfClosedPoint_apply] using he

theorem locus_mem (hN : 2 ≤ n+1) (φ : aut F A) (ψ : Aut (over F)) (e : A →ₐ[ℂ] ℂ) :
    complexPoint e ∈ locus F φ ψ ↔ specialize F e φ = ψ := by
  rw [locus,Set.mem_iInter]
  simp only [Set.mem_preimage,Set.mem_singleton_iff,complexPoint,
    ← Scheme.Hom.comp_apply (Spec.map (ofHom e.toRingHom)),point_evaluation]
  exact ⟨point_ext F hN,fun h p => by rw [h]⟩

def fromLabels (x : (group F → ℂ) →ₐ[ℂ] A) : aut F A :=
  action (source F A) (constant F (Nat.succ_pos n) A x)

theorem extend_fromLabels (x : (group F → ℂ) →ₐ[ℂ] A) (e : A →ₐ[ℂ] B) :
    extend F e (fromLabels F x) = fromLabels F (e.comp x) := by
  rw [fromLabels,fromLabels,extend,action_change]
  apply congrArg (action _)
  exact Subtype.ext ((groupChange_val _ _ _ _ _).trans (constant_comp _ _ _ _).symm)

theorem specialize_fromLabels (x : (group F → ℂ) →ₐ[ℂ] A) (e : A →ₐ[ℂ] ℂ)
    (g : group F) (he : e.comp x = Pi.evalAlgHom ℂ (fun _ => ℂ) g) :
    specialize F e (fromLabels F x) = action F g := by
  rw [fromLabels,specialize,action_change]
  apply congrArg (action _)
  apply Subtype.ext
  rw [groupChange_val,← constant_comp,he,constant_eval]

theorem onto_finiteType [Algebra.FiniteType ℂ A] (hN : 5 ≤ n+1) (hLin : LinearAction.Linear F)
    (φ : aut F A) : ∃ x : (group F → ℂ) →ₐ[ℂ] A, fromLabels F x = φ := by
  have : Finite (group F) := ProjectiveAut.finite_group F (by omega)
  let g (e : A →ₐ[ℂ] ℂ) := LinearAction.equivalence F hN hLin (specialize F e φ)
  have he (e : A →ₐ[ℂ] ℂ) : action F (g e) = specialize F e φ :=
    (LinearAction.equivalence F hN hLin).symm_apply_apply _
  have hs (e : A →ₐ[ℂ] ℂ) (i : group F) :
      complexPoint e ∈ locus F φ (action F i) ↔ g e = i := by
    rw [locus_mem F (by omega),← he]
    exact (LinearAction.faithful F (by omega)).eq_iff
  obtain ⟨x,hx⟩ := assignment g _ (fun i => locus_closed F (by omega) φ (action F i)) hs
  exact ⟨x,ext F hN fun e => (specialize_fromLabels F x e _ (hx e)).trans (he e)⟩

end NcCubic.Paper.SchemeAut.Constant
