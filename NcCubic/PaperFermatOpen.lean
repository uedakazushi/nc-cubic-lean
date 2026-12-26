/- Components on a dense open, and the punctured fixed scheme. -/
module
public import NcCubic.PaperFermatComponents

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open PrimeSpectrum
open JacobiRestriction (parameter)

section Open
variable {X : Type*} [TopologicalSpace X] {U : Set X}

/-- Restriction gives a bijection when the open meets every component. -/
def openComponents (hU : IsOpen U)
    (hmeet : ∀ Z ∈ irreducibleComponents X, (Z ∩ U).Nonempty) :
    irreducibleComponents X ≃ irreducibleComponents U := by
  let j : U → X := Subtype.val
  have he : Topology.IsOpenEmbedding j := hU.isOpenEmbedding_subtypeVal
  have h (Z : irreducibleComponents X) :
      j ⁻¹' Z.val ∈ irreducibleComponents U := by
    apply preimage_mem_irreducibleComponents Z.property he
    rw [show Set.range j = U from Subtype.range_val]
    exact hmeet _ Z.property
  refine Equiv.ofBijective (fun Z => ⟨j ⁻¹' Z.val,h Z⟩) ⟨?_,?_⟩
  · have hc (Z : irreducibleComponents X) :
        closure (j '' (j ⁻¹' Z.val)) = Z.val :=
      closure_image_preimage_of_isPreirreducible j he.isOpenMap Z.val (h Z).1.1
        Z.property.1.2 (isClosed_of_mem_irreducibleComponents _ Z.property)
    intro Z W heq
    have hz : j ⁻¹' Z.val = j ⁻¹' W.val := congrArg Subtype.val heq
    exact Subtype.ext ((hc Z).symm.trans
      ((congrArg (fun T => closure (j '' T)) hz).trans (hc W)))
  · rintro ⟨Z,hZ⟩
    obtain ⟨W,hW,hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
      (hZ.1.image j he.continuous.continuousOn)
    have hz : Z ⊆ j ⁻¹' W := Set.image_subset_iff.mp hsub
    exact ⟨⟨W,hW⟩,Subtype.ext (Set.Subset.antisymm (hZ.2 (h ⟨W,hW⟩).1 hz) hz)⟩

end Open

variable {N : ℕ} (hN : 5 ≤ N)

def complexPoint (x : Fixed N →ₐ[ℂ] ℂ) : PrimeSpectrum (Fixed N) :=
  ⟨RingHom.ker x.toRingHom,RingHom.ker_isPrime _⟩

def ambient (x : Fixed N →ₐ[ℂ] ℂ) : Param N →ₐ[ℂ] ℂ := x.comp (fixedQuotient N)

def tensor (x : Fixed N →ₐ[ℂ] ℂ) : Trivector N := parameter (ambient x)

theorem complexPoint_closed (x : Fixed N →ₐ[ℂ] ℂ) : IsClosed {complexPoint x} := by
  rw [isClosed_singleton_iff_isMaximal]
  exact RingHom.ker_isMaximal_of_surjective x.toRingHom
    (fun c => ⟨algebraMap ℂ _ c, x.commutes c⟩)

def fromFrame (ρ : Partition N) (v : Frame N ℂ) : Fixed N →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (poissonIdeal N) (frames ρ v)
    (fun _ hp => coneIdeal_le ρ v (poisson_le_cone ρ (by omega) hp))

theorem ambient_frame (ρ : Partition N) (v : Frame N ℂ) :
    ambient (fromFrame hN ρ v) = frames ρ v := Ideal.Quotient.liftₐ_comp _ _ _

def zeroPoint := fromFrame hN (onePart (by omega)) 0

theorem tensor_zeroPoint : tensor (zeroPoint hN) = 0 := by
  rw [tensor,zeroPoint,ambient_frame,zero_frames]

theorem tensor_injective : Function.Injective (tensor (N := N)) :=
  fun _ _ h => Ideal.Quotient.algHom_ext ℂ (parameter_injective h)

theorem frame_zero (ρ : Partition N) : fromFrame hN ρ 0 = zeroPoint hN := by
  apply tensor_injective
  rw [tensor_zeroPoint,tensor,ambient_frame,zero_frames]

theorem complexPoint_in_locus (ρ : Partition N) (x : Fixed N →ₐ[ℂ] ℂ) :
    complexPoint x ∈ locus hN ρ ↔ coneIdeal ρ ≤ RingHom.ker (ambient x).toRingHom := by
  constructor
  · intro h p hp
    exact h ((component_mem hN ρ p).mpr hp)
  · intro h z
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact fun hp => h ((component_mem hN ρ p).mp hp)

theorem frame_mem (ρ : Partition N) (v : Frame N ℂ) :
    complexPoint (fromFrame hN ρ v) ∈ locus hN ρ := by
  rw [complexPoint_in_locus,ambient_frame]
  exact coneIdeal_le ρ v

theorem zero_mem (ρ : Partition N) : complexPoint (zeroPoint hN) ∈ locus hN ρ := by
  rw [← frame_zero hN ρ]
  exact frame_mem hN ρ _

def punctured := ({complexPoint (zeroPoint hN)} : Set (PrimeSpectrum (Fixed N)))ᶜ

theorem locus_meets (ρ : Partition N) : (locus hN ρ ∩ punctured hN).Nonempty := by
  let p : PrimeSpectrum (Fixed N) := ⟨component hN ρ,inferInstance⟩
  refine ⟨p,Set.Subset.refl _,?_⟩
  intro he
  change p = complexPoint (zeroPoint hN) at he
  let B := owner ρ ⟨0,by omega⟩
  let i : Triple N := pivot ρ B
  apply u_not_mem ρ (inside_pivot ρ B) (pivot ρ B).injective
  apply (component_mem hN ρ (u i)).mp
  change fixedQuotient N (u i) ∈ p.asIdeal
  rw [he,← frame_zero hN ρ]
  change ambient (fromFrame hN ρ 0) (u i) = 0
  rw [ambient_frame,frames_in ρ _ (inside_pivot ρ B)]
  exact plucker_zero_column _ _ 0 (fun _ => rfl)

def puncturedEquiv : Partition N ≃ irreducibleComponents (punctured hN) :=
  (componentEquiv hN).trans (openComponents (complexPoint_closed _).isOpen_compl (by
    intro Z hZ
    obtain ⟨ρ,hρ⟩ := (componentEquiv hN).surjective ⟨Z,hZ⟩
    have he : locus hN ρ = Z := congrArg Subtype.val hρ
    rw [← he]
    exact locus_meets hN ρ))

end NcCubic.Paper.Fermat
