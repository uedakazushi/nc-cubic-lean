/- Properness over the local base turns coverage of the closed fibre
by the principal subopens into coverage of the entire hypersurface. -/
module
public import NcCubic.PolarAffineLocus
public import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open CommRingCat (ofHom)
open SchemeAut (over projection chartι chartι_projection onChart chartι_transport)
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]
open IsLocalRing (closedPoint maximalIdeal specializes_closedPoint)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

theorem proper_projection (F : Equation (n+1) A) : IsProper (projection F) := by
  have : IsProper (projToSpecCoeff A n) :=
    Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff A n
  unfold projection
  infer_instance

namespace Patches
variable [IsLocalRing A] {F G : Equation (n+1) A} {φ : over F ≅ over G} (T : Patches φ)

instance open_source (i : Fin (n+1)) : IsOpenImmersion (T.source i) := by
  unfold source patch
  infer_instance

theorem closed_cover (x : F.hypersurface) (hx : projection F x = closedPoint A) :
    ∃ i, x ∈ Set.range (T.source i) := by
  obtain ⟨i,hi⟩ := F.standardOpen_cover x
  rw [← SchemeAut.chartι_range] at hi
  obtain ⟨z,rfl⟩ := hi
  have hle := (chart_over_closedPoint F i z).mpr hx
  have hs := hle (T.small i)
  have hn : T.b i ∉ z.asIdeal := by
    intro hb
    have hu := z.asIdeal.sub_mem hb hs
    rw [sub_sub_cancel] at hu
    exact z.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hu)
  have hm := (PrimeSpectrum.mem_basicOpen _ _).mpr hn
  change z ∈ (PrimeSpectrum.basicOpen (T.b i) : Set (PrimeSpectrum (F.Chart i))) at hm
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away (T.b i))] at hm
  obtain ⟨y,rfl⟩ := hm
  exact ⟨i,y,rfl⟩

theorem cover (x : F.hypersurface) : ∃ i, x ∈ Set.range (T.source i) := by
  let U : Set F.hypersurface := ⋃ i, Set.range (T.source i)
  have hu : IsOpen U := isOpen_iUnion fun i => (T.source i).isOpenEmbedding.isOpen_range
  have := proper_projection F
  have hc := (projection F).isClosedMap _ hu.isClosed_compl
  by_contra hn
  have hx : x ∈ Uᶜ := fun h => hn (Set.mem_iUnion.mp h)
  obtain ⟨z,hz,he⟩ := (specializes_closedPoint (projection F x)).mem_closed hc
    (Set.mem_image_of_mem (projection F) hx)
  exact hz (Set.mem_iUnion.mpr (T.closed_cover z he))

def affineCover : F.hypersurface.AffineOpenCover where
  I₀ := Fin (n+1)
  X i := CommRingCat.of (Localization.Away (T.b i))
  f := T.source
  idx x := (T.cover x).choose
  covers x := (T.cover x).choose_spec

theorem hom_ext {Y : Scheme} {f g : F.hypersurface ⟶ Y}
    (h : ∀ i, T.source i ≫ f = T.source i ≫ g) : f = g :=
  T.affineCover.openCover.hom_ext f g h

end Patches

end NcCubic.Paper.Moving
