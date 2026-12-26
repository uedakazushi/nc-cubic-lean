/- The scheme fibre product from compatible ring maps on coordinate cones.
All source projections use the same degree-one parameters. -/
module

public import NcCubic.PaperCoverPoints
public import NcCubic.PaperCoverGluing

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjShared (mapDomain)

variable {ι R D : Type} {S : ι → Type} [CommRing R] [CommRing D] [∀ i, CommRing (S i)]

/-- The coproduct universal property over the common base ring. -/
def RingAmalgam (p : ∀ i, R →+* S i) (q : R →+* D) (r : ∀ i, S i →+* D) : Prop :=
  ∀ {A : Type} [CommRing A] (a : R →+* A) (b : ∀ i, S i →+* A),
    (∀ i, (b i).comp (p i) = a) →
    ∃! c : D →+* A, c.comp q = a ∧ ∀ i, c.comp (r i) = b i

variable {σ υ : Type} {τ : ι → Type}
    [SetLike σ R] [AddSubgroupClass σ R]
    [SetLike υ D] [AddSubgroupClass υ D]
    [∀ i, SetLike (τ i) (S i)] [∀ i, AddSubgroupClass (τ i) (S i)]
    {𝒜 : ℕ → σ} {𝒞 : ℕ → υ} {ℬ : ∀ i, ℕ → τ i}
    [GradedRing 𝒜] [GradedRing 𝒞] [∀ i, GradedRing (ℬ i)]
    (p : ∀ i, 𝒜 →+*ᵍ ℬ i) (q : 𝒜 →+*ᵍ 𝒞) (r : ∀ i, ℬ i →+*ᵍ 𝒞)
    (hp : ∀ i, mapDomain _ _ (p i) = ⊤) (hq : mapDomain _ _ q = ⊤)
    (hr : ∀ i, mapDomain _ _ (r i) = ⊤)
    (he : ∀ i, (r i).comp (p i) = q)
    (ham : RingAmalgam (fun i => (p i : R →+* S i)) (q : R →+* D) (fun i => (r i : S i →+* D)))

include he ham in
theorem projMap_liftOn {s : R} (hs : s ∈ 𝒜 1) :
    LiftOn (fun i => projMap (p i) (hp i)) (projMap q hq)
      (fun i => projMap (r i) (hr i)) (Proj.basicOpen 𝒜 s) := by
  intro T g v hg hv
  obtain ⟨a,ha,rfl⟩ := exists_chartPoint hs g hg
  have hb' (i : ι) := exists_chartPoint (GradedRingHom.map_mem (p i) hs) (v i)
    (projMap_mem_of_comp hs (p i) (hp i) (hv i) hg)
  choose b hb hbv using hb'
  have hab (i : ι) : (b i).comp (p i : R →+* S i) = a :=
    (chartPoint_comp_iff hs a ha (p i) (hp i) _ (b i) (hb i) rfl).mp <|
      by rw [hbv i]; exact hv i
  obtain ⟨c,⟨hca,hcb⟩,huniq⟩ := ham a b hab
  have hc : c (q s) = 1 := (DFunLike.congr_fun hca s).trans ha
  have hcomm (i : ι) : r i (p i s) = q s := DFunLike.congr_fun (he i) s
  refine ⟨chartPoint (GradedRingHom.map_mem q hs) c hc, ⟨?_,?_⟩,?_⟩
  · exact (chartPoint_comp_iff hs a ha q hq _ c hc rfl).mpr hca
  · intro i
    exact ((chartPoint_comp_iff _ (b i) (hb i) (r i) (hr i) _ c hc (hcomm i)).mpr
      (hcb i)).trans (hbv i)
  · rintro w ⟨hwa,hwb⟩
    have hw := projMap_mem_of_comp hs q hq hwa hg
    obtain ⟨d,hd,rfl⟩ := exists_chartPoint (GradedRingHom.map_mem q hs) w hw
    have hdc : d = c := huniq d ⟨(chartPoint_comp_iff hs a ha q hq _ d hd rfl).mp hwa,
      fun i => (chartPoint_comp_iff _ (b i) (hb i) (r i) (hr i) _ d hd
        (hcomm i)).mp ((hwb i).trans (hbv i).symm)⟩
    subst d
    rfl

include ham in
def projMap_limit {J : Type} (x : J → R) (hx : ∀ i, x i ∈ 𝒜 1)
    (hc : ⨆ i, Proj.basicOpen 𝒜 (x i) = ⊤) :
    IsLimit (WidePullbackCone.mk (projMap q hq) (fun i => projMap (r i) (hr i))
      (f := fun i => projMap (p i) (hp i))
      (fun i => projMap_comp (p i) q (r i) (hp i) hq (hr i) (he i) x hx hc)) :=
  wideLimit _ _ _ _ _ hc (fun i => projMap_liftOn p q r hp hq hr he ham (hx i))

end NcCubic.Paper.CriticalCover
