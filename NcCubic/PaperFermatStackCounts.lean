/- Transfer to the quotient topology of the atlas, including its open
complement of the zero orbit. -/
module
public import NcCubic.PaperFermatStackOrbit
public import NcCubic.PaperFermatStackGenerating

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat.Symmetry
open Family ProjectiveAut Topology
variable {N : ℕ} (hN : 5 ≤ N)

theorem zero_fixed (p : Aut N) :
    homeomorphs (show 0 < N by omega) p (complexPoint (zeroPoint hN)) =
      complexPoint (zeroPoint hN) := by
  let x : Family.ChartAlgebra (equation N).form →ₐ[ℂ] ℂ := zeroPoint hN
  have hx : (solutions (equation N).form x).val = 0 := by
    apply (exteriorTrivectorEquiv N).injective
    rw [map_zero]
    exact tensor_zeroPoint hN
  have he : x.comp (action (equation N) p).toAlgHom = x := by
    apply (solutions (equation N).form).injective
    apply Subtype.ext
    rw [action_eval,hx,Change.tensor,map_zero,smul_zero]
  exact congrArg complexPoint he

variable {Y : Type*} [TopologicalSpace Y] (q : PrimeSpectrum (Fixed N) → Y)
  (hq : IsQuotientMap q)
  (hf : ∀ x y, q x = q y ↔ ∃ g, homeomorphs (show 0 < N by omega) g x = y)

abbrev nonzero : Set Y := ({q (complexPoint (zeroPoint hN))} : Set Y)ᶜ

omit [TopologicalSpace Y] in
include hf in
theorem preimage_nonzero : q ⁻¹' nonzero hN q = punctured hN := by
  ext x
  apply not_congr
  change q x = q (complexPoint (zeroPoint hN)) ↔ x = complexPoint (zeroPoint hN)
  rw [eq_comm,hf]
  exact ⟨by rintro ⟨g,rfl⟩; exact zero_fixed hN g,fun h => ⟨1,(zero_fixed hN 1).trans h.symm⟩⟩

include hf hq in
theorem nonzero_open : IsOpen (nonzero hN q) := by
  rw [← hq.isCoinducing.isOpen_preimage,preimage_nonzero hN q hf]
  exact (complexPoint_closed _).isOpen_compl

def imageEquiv (hq : IsQuotientMap q)
    (hf : ∀ x y, q x = q y ↔ ∃ g, homeomorphs (show 0 < N by omega) g x = y) :
    Quotient (moveComponents hN) ≃ irreducibleComponents Y :=
  have : TopologicalSpace.NoetherianSpace (PrimeSpectrum (Fixed N)) :=
    noetherian (equation N)
  ComponentOrbit.equiv _ q (ComponentOrbit.saturation_of_fibres _ q hf) hq

def quotientEquiv (hq : IsQuotientMap q)
    (hf : ∀ x y, q x = q y ↔ ∃ g, homeomorphs (show 0 < N by omega) g x = y) :
    irreducibleComponents Y ≃ Shapes N :=
  (imageEquiv hN q hq hf).symm.trans (quotientShape hN)

include hf hq in
theorem meets_nonzero (Z : Set Y) (hZ : Z ∈ irreducibleComponents Y) :
    (Z ∩ nonzero hN q).Nonempty := by
  obtain ⟨c,hc⟩ := (imageEquiv hN q hq hf).surjective ⟨Z,hZ⟩
  induction c using Quotient.inductionOn with | _ c =>
  obtain ⟨ρ,rfl⟩ := (componentEquiv hN).surjective c
  have he : q '' locus hN ρ = Z := congrArg Subtype.val hc
  obtain ⟨x,hx,hx'⟩ := locus_meets hN ρ
  rw [← he]
  rw [← preimage_nonzero hN q hf] at hx'
  exact ⟨q x,⟨x,hx,rfl⟩,hx'⟩

def nonzeroEquiv (hq : IsQuotientMap q)
    (hf : ∀ x y, q x = q y ↔ ∃ g, homeomorphs (show 0 < N by omega) g x = y) :
    irreducibleComponents (nonzero hN q) ≃ Shapes N :=
  (openComponents (nonzero_open hN q hq hf) (meets_nonzero hN q hq hf)).symm.trans
    (quotientEquiv hN q hq hf)

include hf hq in
theorem generating : (Nat.card (irreducibleComponents Y) : ℂ) = series.coeff N := by
  rw [series_coeff,Nat.card_congr (quotientEquiv hN q hq hf)]

include hf hq in
theorem count_nonzero :
    Nat.card (irreducibleComponents (nonzero hN q)) = Nat.card (irreducibleComponents Y) :=
  Nat.card_congr ((nonzeroEquiv hN q hq hf).trans (quotientEquiv hN q hq hf).symm)

end NcCubic.Paper.Fermat.Symmetry
