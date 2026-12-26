/- Nondegeneracy, comparison with the two sharp maps, and agreement on
changing the scalar slice or the chosen nonzero gradient component. -/
module
public import NcCubic.PaperIntegralsClosed

@[expose] public noncomputable section
namespace NcCubic.Paper.Integrals
open BlockRank Log Fibres Filter Topology MvPolynomial Module Matrix
variable {k m : ℕ}

theorem inverse_ambient {F : Poly k m} {f : Potentials k m} (hsum : F = ∑ s, part f s)
    {x : Space k m} (hx : x ≠ 0) (hr : RegularAt F x) {j : Fin k → Fin 3} (h : Valid F j x)
    (φ : Dual ℂ (ProjectiveTangent x)) (u v : Vertical f x)
    (hu : toAmbient f x u = ambientSharp F x φ) :
    twoForm F j x ![u.val,v.val] = φ (toAmbient f x v) := by
  let ψ := (ℂ ∙ x).mkQ.dualMap φ
  let w : Vertical f x := ⟨_,sharp_le_ker hsum x ⟨ψ,rfl⟩⟩
  have he : u = w := (vertical_dimensions hsum hx hr).2.1 hu
  rw [he]
  exact inverse_cone hsum h ψ v

theorem inverse_cubic {F : Poly k m} {f : Potentials k m} (hsum : F = ∑ s, part f s)
    {x : Space k m} (hx : x ≠ 0) (hr : RegularAt F x) {j : Fin k → Fin 3} (h : Valid F j x)
    (φ : Dual ℂ (tangent F x)) (u v : Vertical f x)
    (hu : toCubic hsum x u = restrictedSharp F x φ) :
    twoForm F j x ![u.val,v.val] = φ (toCubic hsum x v) := by
  let ψ := Subspace.dualLift (tangent F x) φ
  have ha : toAmbient f x u = ambientSharp F x ψ := congrArg Subtype.val hu
  rw [inverse_ambient hsum hx hr h ψ u v ha]
  exact Subspace.dualLift_of_mem (toCubic hsum x v).property

theorem nondegenerate {F : Poly k m} {f : Potentials k m} (hsum : F = ∑ s, part f s)
    {x : Space k m} {j : Fin k → Fin 3} (h : Valid F j x)
    (v : Vertical f x) (hv : ∀ u : Vertical f x, twoForm F j x ![u.val,v.val] = 0) :
    v = 0 := by
  apply Subtype.ext
  apply Module.eval_apply_injective ℂ
  ext φ
  let u : Vertical f x := ⟨_,sharp_le_ker hsum x ⟨φ,rfl⟩⟩
  change φ v.val = φ 0
  rw [map_zero]
  exact (inverse_cone hsum h φ v).symm.trans (hv u)

theorem vertical_smul {f : Potentials k m} (hf : ∀ s, (f s).IsHomogeneous 3)
    {x : Space k m} (v : Vertical f x) (a : ℂ) : a • v.val ∈ Vertical f (a • x) := by
  rw [Vertical,LinearMap.mem_ker]
  funext i
  rw [dvalues_apply,differential_smul (weight_system hf i)]
  have hv : dvalues (system f) x v.val = 0 := v.property
  exact mul_eq_zero_of_right _ (congrFun hv i)

theorem compatible {F : Poly k m} {f : Potentials k m} (hsum : F = ∑ s, part f s)
    (hf : ∀ s, (f s).IsHomogeneous 3) (hF : F.IsHomogeneous 3)
    {x : Space k m} (hr : RegularAt F x) {a : ℂ} (ha : a ≠ 0)
    {i j : Fin k → Fin 3} (hi : Valid F i x) (hj : Valid F j (a • x))
    (u v : Vertical f x) :
    twoForm F j (a • x) ![a • u.val,a • v.val] = twoForm F i x ![u.val,v.val] := by
  have hu : u.val ∈ (sharp m (grad F x)).range := by
    rw [sharp_eq_ker hsum x hr.1]
    exact u.property
  obtain ⟨φ,hφ⟩ := hu
  let w : Vertical f (a • x) := ⟨_,vertical_smul hf v a⟩
  have he : sharp m (grad F (a • x)) (a⁻¹ • φ) = a • u.val := by
    rw [sharp_smul hF,map_smul,hφ,sq,mul_smul,smul_inv_smul₀ ha]
  rw [← he]
  refine (inverse_cone hsum hj (a⁻¹ • φ) w).trans ?_
  change a⁻¹ • φ (a • v.val) = _
  rw [map_smul,inv_smul_smul₀ ha,← hφ,inverse_cone hsum hi]

end NcCubic.Paper.Integrals
