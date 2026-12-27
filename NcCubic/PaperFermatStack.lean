/- A-v66, Theorem pg-fermat-relative-count (2). The space of the
stack is the space of field-valued points of the fppf stackification
with the topology tested on all maps from algebraic spaces. -/
module
public import NcCubic.PaperFixedPoints
public import NcCubic.PaperFermatStackIndex

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry Fermat Fermat.Symmetry ProjectiveAut StackQuotient
attribute [local instance] Suitable.pointTopology
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

/-- For every site containing the presentation, the image of a
coordinate component is indexed by its partition of part sizes.
Restriction to the complement of the zero orbit is componentwise. -/
def FermatStackStatement : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n),
  let N := n+2
  let hN : 5 ≤ N := by omega
  let h : 0 < N := by omega
  let G := presentation (equation N) h
  GeometricAction (equation N) hN ∧
  (∀ p : Symmetry.Aut N, ∃ z σ, normalized z σ = p) ∧
  (∃ e : Symmetry.Aut N ≃* Monomial N, ∀ z σ, e (normalized z σ) = element z σ) ∧
  (∀ ρ τ : Partition N, (moveComponents hN).r (componentEquiv hN ρ)
    (componentEquiv hN τ) ↔ shape ρ = shape τ) ∧
  (∃ C : BigFppfSite.{0}, Suitable C G) ∧
  ∀ (C : BigFppfSite.{0}) (H : Suitable C G),
    let q : PrimeSpectrum (Fixed N) → H.points := H.atlas
    let U := nonzero hN q
    H.quotient.p.IsStackInGroupoids.{0} (BigFppfOver.topology C SchemeOrbit.Base H.base) ∧
    Chart G H.atlas ∧ IsOpen U ∧ q ⁻¹' U = punctured hN ∧
    (∃ (e : Shapes N ≃ irreducibleComponents H.points)
       (f : Shapes N ≃ irreducibleComponents U),
      (∀ ρ : Partition N, (e (shape ρ)).val = q '' locus hN ρ) ∧
      ∀ i, (f i).val = Subtype.val ⁻¹' (e i).val) ∧
    Nat.card (irreducibleComponents H.points) = Nat.card (Shapes N) ∧
    (Nat.card (irreducibleComponents H.points) : ℂ) = series.coeff N ∧
    Nat.card (irreducibleComponents U) = Nat.card (irreducibleComponents H.points)

theorem fermatStack : FermatStackStatement := by
  intro n hn
  let N := n+2
  let hN : 5 ≤ N := by omega
  let h : 0 < N := by omega
  refine ⟨geometricAction _ hN,decomposition h,⟨groupEquiv h,groupEquiv_normalized h⟩,
    orbit_iff hN,exists_site _,?_⟩
  intro C H
  let q : PrimeSpectrum (Fixed N) → H.points := H.atlas
  have hc := stackChart (equation N) H
  have he := chart_eq (equation N) h q hc
  have hq := hc.quotient
  exact ⟨H.stackInGroupoids,hc,nonzero_open hN q hq he,preimage_nonzero hN q he,
    indexed_both hN q hq he,Nat.card_congr (quotientEquiv hN q hq he),
    generating hN q hq he,count_nonzero hN q hq he⟩

end NcCubic.Paper
