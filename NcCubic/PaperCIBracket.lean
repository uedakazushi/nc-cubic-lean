/- From an actual relative structure-sheaf biderivation to the
matrices on the normalized affine charts. -/
module

public import NcCubic.PaperCILift
public import NcCubic.PaperVanishingDual
public import NcCubic.Geometry.SheafBiderivation

@[expose] public noncomputable section
namespace NcCubic.Paper.Adjunction
open AlgebraicGeometry Geometry LowTwist LowTwist.Variety

variable {r n : ℕ} (Z : Variety r n) (B : StructureSheafBiderivation Z.scheme)
    (hB : B.IsRelative Z.proj)

def chartEntries : Entries Z := fun a j k => B.bracket (Z.U a) (Z.ratio a j) (Z.ratio a k)

theorem ratio_one (a : Idx r) : Z.ratio a a = 1 := by
  rw [ratio,← sub_eq_zero,← map_one (Z.sectionsMap a),← map_sub,
    ← RingHom.mem_ker,Z.sections_ker]
  exact Ideal.mem_sup_right (Ideal.subset_span rfl)

theorem chart_normalized (a j : Idx r) : chartEntries Z B a j a = 0 := by
  rw [chartEntries,ratio_one]
  have h := B.leibniz (Z.U a) (Z.ratio a j) 1 1
  simpa using h

include hB in
theorem chart_tangent (x : Z.Point) (a : Idx r) (ha : x.coord a ≠ 0) (j : Idx r) :
    lift (chartEntries Z B) x a ha j ∈ tangent x := by
  let := (Z.kMap a).toAlgebra
  let H : Derivation ℂ (Z.R a) (Z.R a) := B.hamiltonian Z.proj hB (Z.U a) (Z.ratio a j)
  let t := (x.coord a)⁻¹
  have ht : t ≠ 0 := inv_ne_zero ha
  let y := scale x t ht
  have hy : y.coord a = 1 := inv_mul_cancel₀ ha
  have h : y.coord a ≠ 0 := ne_zero_of_eq_one hy
  let l : Z.Cov a := H.liftKaehlerDifferential
  have he : lift (chartEntries Z B) x a ha j = x.coord a ^ 2 • pointVector y a h l := by
    ext k
    rw [lift,Pi.smul_apply,smul_eq_mul,pointVector,
      cEv_scale x ha (t := t) (ht := ht) h]
    exact congrArg (fun z => x.coord a ^ 2 * cEv x a ha z)
      (H.liftKaehlerDifferential_comp_D (Z.ratio a k)).symm
  rw [he,← scale_tangent x t ht]
  exact Submodule.smul_mem _ _ (pointVector_tangent y a h hy l)

theorem chart_zero (a : Idx r) (h : ∀ i j, chartEntries Z B a i j = 0)
    (hr : B.IsRelative Z.proj) (u v : Z.R a) : B.bracket (Z.U a) u v = 0 := by
  have he (s : Z.R a) (hs : ∀ j, B.bracket (Z.U a) s (Z.ratio a j) = 0)
      (t : Z.R a) : B.bracket (Z.U a) s t = 0 := by
    obtain ⟨g,rfl⟩ := Z.sections_surjective a t
    induction g using MvPolynomial.induction_on with
    | C z => rw [Z.sections_coeff,hr]
    | add g h hg hh => rw [map_add,B.add_right,hg,hh,add_zero]
    | mul_X g i hg =>
      rw [map_mul,B.leibniz,← ratio,hs,hg,mul_zero,mul_zero,add_zero]
  exact he u (fun j => by rw [B.skew,he _ (h j),neg_zero]) v

end NcCubic.Paper.Adjunction
