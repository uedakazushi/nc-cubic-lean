/- Descent of the action identities and the Jacobi condition across
the mixed-coordinate charts. -/
module
public import NcCubic.PaperRelativeActionCubic
public import NcCubic.PaperRelativeActionTensor

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeGroup
open Family JacobiEquations MvPolynomial
variable {N : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

omit [Algebra ℂ A] in
theorem cubic_homogeneous (x : Tuple N A) (F : Form N A) : (cubic x F).IsHomogeneous 3 := by
  unfold cubic monomialAction
  refine IsHomogeneous.sum _ _ _ fun _ _ => IsHomogeneous.sum _ _ _ fun _ _ =>
    IsHomogeneous.sum _ _ _ fun _ _ => IsHomogeneous.sum _ _ _ fun _ _ => ?_
  exact ((isHomogeneous_C_mul_X _ _).mul (isHomogeneous_X _ _)).mul (isHomogeneous_X _ _)

theorem form_ext {F G : Form N A}
    (h : ∀ (B : Type) [CommRing B] [Algebra ℂ B] [IsLocalRing B] (f : A →ₐ[ℂ] B),
      map f.toRingHom F = map f.toRingHom G) : F = G := by
  apply MvPolynomial.ext
  intro d
  apply ext_local
  intro B _ _ _ f
  have he := congrArg (fun p : Form N B => p.coeff d) (h B f)
  rw [coeff_map,coeff_map] at he
  exact he

theorem tensor_ext {P Q : Exterior N A}
    (h : ∀ (B : Type) [CommRing B] [Algebra ℂ B] [IsLocalRing B] (f : A →ₐ[ℂ] B),
      tensorBase f.toRingHom P = tensorBase f.toRingHom Q) : P = Q := by
  apply (basis N A).equivFun.injective
  funext s
  apply ext_local
  intro B _ _ _ f
  have he := congrArg (basis N B).equivFun (h B f)
  rw [tensorBase,tensorBase,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at he
  exact congrFun he s

omit [Algebra ℂ A] in
theorem jacobi_change (g : Change N A) (F : Form N A) (P : Exterior N A) :
    Jacobi (Change.cubic g F) (Change.tensor g P) ↔ Jacobi F P := by
  have he (G : Form N A) (Q : Exterior N A) :
      Jacobi G Q ↔ equationsIdeal G (ordered Q) ≤ RingHom.ker (RingHom.id A) := by
    rw [ideal_le_iff,map_id,tensorBase_id]
  rw [he,he,Change.ideal_eq]

variable [NeZero N]

theorem cubic_mul (x y : Point N A) {F : Form N A} (hF : F.IsHomogeneous 3) :
    cubic (x*y).val F = cubic x.val (cubic y.val F) := by
  apply form_ext
  intro B _ _ _ f
  obtain ⟨g,hg⟩ := Point.lift (Point.base f x)
  obtain ⟨k,hk⟩ := Point.lift (Point.base f y)
  rw [cubic_base,cubic_base,cubic_base]
  change cubic (Point.base f (x*y)).val _ =
    cubic (Point.base f x).val (cubic (Point.base f y).val _)
  rw [Point.base_mul,← hg,← hk,← Point.change_mul]
  rw [show ∀ z : Change N B, (Point.change z).val = raw z from fun _ => rfl,
    cubic_raw _ (hF.map f.toRingHom)]
  simp only [Point.change,cubic_raw _ (hF.map f.toRingHom),
    Change.cubic_mul]
  exact (cubic_raw g (Change.cubic_homogeneous k (hF.map f.toRingHom))).symm

theorem tensor_mul (x y : Point N A) (P : Exterior N A) :
    tensor (x*y).val P = tensor x.val (tensor y.val P) := by
  apply tensor_ext
  intro B _ _ _ f
  obtain ⟨g,hg⟩ := Point.lift (Point.base f x)
  obtain ⟨k,hk⟩ := Point.lift (Point.base f y)
  rw [tensor_base,tensor_base,tensor_base]
  change tensor (Point.base f (x*y)).val _ =
    tensor (Point.base f x).val (tensor (Point.base f y).val _)
  rw [Point.base_mul,← hg,← hk,← Point.change_mul]
  simp only [Point.change,tensor_raw,Change.tensor_mul]

theorem jacobi (x : Point N A) {F : Form N A} (hF : F.IsHomogeneous 3)
    {P : Exterior N A} (hP : Jacobi F P) : Jacobi (cubic x.val F) (tensor x.val P) := by
  intro t
  apply form_ext
  intro B _ _ _ f
  obtain ⟨g,hg⟩ := Point.lift (Point.base f x)
  have he := (jacobi_change g _ _).mpr (jacobi_base f.toRingHom hP)
  have h : f.toRingHom ∘ x.val = raw g := congrArg Subtype.val hg.symm
  rw [map_zero,← self_map,← ordered_base,cubic_base,tensor_base,h,
    cubic_raw _ (hF.map f.toRingHom),tensor_raw]
  exact he t

end NcCubic.Paper.RelativeGroup
