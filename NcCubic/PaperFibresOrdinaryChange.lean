/- A change in the indices of the same homogeneous pieces. Empty
degrees may be inserted. Homogeneous prime ideals and homogeneous
fractions are transported without changing their underlying data. -/
module
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 ℬ : ℕ → σ} [GradedRing 𝒜] [GradedRing ℬ]

/-- Each graded piece embeds by the identity in one graded piece
of a second grading of the same ring. -/
structure Reindex (𝒜 ℬ : ℕ → σ) where
  degree : ℕ → ℕ
  zero : degree 0 = 0
  positive : ∀ i, 0 < i → 0 < degree i
  mem : ∀ {i} {x : A}, x ∈ 𝒜 i → x ∈ ℬ (degree i)

namespace Reindex
variable (h : Reindex 𝒜 ℬ) (g : Reindex ℬ 𝒜)

include h in
theorem core_le (I : Ideal A) :
    (I.homogeneousCore 𝒜).toIdeal ≤ (I.homogeneousCore ℬ).toIdeal := by
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨x,i,hi⟩,hx,rfl⟩
  exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨_,h.mem hi⟩ hx

include h g in
theorem core_eq (I : Ideal A) :
    (I.homogeneousCore 𝒜).toIdeal = (I.homogeneousCore ℬ).toIdeal :=
  le_antisymm (h.core_le I) (g.core_le I)

include h in
theorem homogeneous {I : Ideal A} (hI : I.IsHomogeneous 𝒜) : I.IsHomogeneous ℬ := by
  apply (Ideal.IsHomogeneous.iff_eq _ _).mpr
  have e := h.core_le I
  rw [hI.toIdeal_homogeneousCore_eq_self] at e
  exact le_antisymm (Ideal.toIdeal_homogeneousCore_le _ _) e

def onPoints (p : ProjectiveSpectrum 𝒜) : ProjectiveSpectrum ℬ where
  asHomogeneousIdeal := ⟨p.1.toIdeal,h.homogeneous p.1.isHomogeneous⟩
  isPrime := p.isPrime
  not_irrelevant_le he := by
    apply p.not_irrelevant_le
    apply (HomogeneousIdeal.irrelevant_le 𝒜).mpr
    intro i hi x hx
    exact he (HomogeneousIdeal.mem_irrelevant_of_mem ℬ (h.positive i hi) (h.mem hx))

def continuousMap : C(ProjectiveSpectrum 𝒜, ProjectiveSpectrum ℬ) where
  toFun := h.onPoints
  continuous_toFun := by
    rw [continuous_iff_isClosed]
    intro s hs
    obtain ⟨t,rfl⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus _ _).mp hs
    exact (ProjectiveSpectrum.isClosed_iff_zeroLocus _ _).mpr ⟨t,rfl⟩

variable {S : Submonoid A}

def fraction (z : NumDenSameDeg 𝒜 S) : NumDenSameDeg ℬ S :=
  ⟨h.degree z.deg,⟨z.num,h.mem z.num.property⟩,⟨z.den,h.mem z.den.property⟩,z.den_mem⟩

def transfer (z : HomogeneousLocalization 𝒜 S) : HomogeneousLocalization ℬ S :=
  Quotient.liftOn' z (fun u => .mk (h.fraction u))
    (fun _ _ e => val_injective S e)

omit [AddSubgroupClass σ A] [GradedRing 𝒜] [GradedRing ℬ] in
theorem transfer_val (z : HomogeneousLocalization 𝒜 S) :
    (h.transfer z).val = z.val := by
  obtain ⟨u,rfl⟩ := z.mk_surjective
  rfl

def transferHom (S : Submonoid A) :
    HomogeneousLocalization 𝒜 S →+* HomogeneousLocalization ℬ S where
  toFun := h.transfer
  map_one' := val_injective _ (by rw [transfer_val,val_one,val_one])
  map_zero' := val_injective _ (by rw [transfer_val,val_zero,val_zero])
  map_add' _ _ := val_injective _ (by rw [transfer_val,val_add,val_add,transfer_val,transfer_val])
  map_mul' _ _ := val_injective _ (by rw [transfer_val,val_mul,val_mul,transfer_val,transfer_val])

theorem transferHom_val (z : HomogeneousLocalization 𝒜 S) :
    (h.transferHom S z).val = z.val := h.transfer_val z

theorem transfer_cancel (z : HomogeneousLocalization 𝒜 S) :
    g.transferHom S (h.transferHom S z) = z := by
  apply val_injective
  rw [transferHom_val,transferHom_val]

end Reindex
end NcCubic.Paper.Fibres.Weighted
