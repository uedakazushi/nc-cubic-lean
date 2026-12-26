/- Finite polynomial charts for the larger two-plane incidence. -/
module
public import NcCubic.GenericPair
public import NcCubic.GenericAdjugate
public import NcCubic.PaperFamilyCoefficients

@[expose] public noncomputable section
namespace NcCubic.Paper.Generic
open Module MvPolynomial BlockRank
open Family (Coeff coefficients)
attribute [local instance] Family.coeffFintype

variable {N m : ℕ} (p : Six → Fin N)

abbrev Free (m : ℕ) := (Σ s, {i : Fin N // i ≠ p s}) ⊕ Fin (finrank ℂ (Allowed m))
abbrev RingOf (m : ℕ) := MvPolynomial (Free p m) ℂ

theorem free_smaller (hn : N = m+6) : Fintype.card (Free p m) < Fintype.card (Coeff N) := by
  have he : Fintype.card (Coeff N) = FermatDimensions.cubics N := by
    let B : Basis (Coeff N) ℂ (Cubics (Fin N)) := basisHomogeneousSubmodule (Fin N) ℂ 3
    have h := finrank_eq_card_basis B
    exact h.symm.trans (by simpa using cubic_finrank (Fin N))
  have hc (a : Fin N) : Fintype.card {i : Fin N // i ≠ a} = m+5 := by
    rw [Fintype.card_subtype_compl (fun i => i = a)]
    simp [hn]
  rw [he,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
  simp only [hc,Finset.sum_const,Finset.card_univ]
  rw [show Fintype.card Six = 6 by decide,smul_eq_mul,hn]
  exact incidence_size m

variable (w : Fin m → Fin N)

def frame : BlockIndex 2 m → Fin N → RingOf p m
  | .inl s, i => if h : i = p s then 1 else X (.inl ⟨s,i,h⟩)
  | .inr j, i => C (Pi.basisFun ℂ _ (w j) i)

variable (e : Fin N ≃ BlockIndex 2 m)

def matrix : Matrix (Fin N) (Fin N) (RingOf p m) := Matrix.of fun i j => frame p w (e j) i

abbrev allowedBasis (m : ℕ) := finBasis ℂ (Allowed m)

def model : MvPolynomial (Fin N) (RingOf p m) :=
  ∑ i, C (X (.inr i)) * changeBy e (matrix p w e) (allowedBasis m i).val

variable (b : Basis (BlockIndex 2 m) ℂ (CoordinateSpace N)) (P : Allowed m)

def input (p : Six → Fin N) (b : Basis (BlockIndex 2 m) ℂ (CoordinateSpace N)) (P : Allowed m) :
    Free p m → ℂ
  | .inl ⟨s,i⟩ => b (.inl s) i.val
  | .inr i => (allowedBasis m).repr P i

variable (hp : ∀ s, b (.inl s) (p s) = 1) (hw : ∀ j, b (.inr j) = Pi.basisFun ℂ _ (w j))

include hp hw in
theorem eval_frame (s : BlockIndex 2 m) (i : Fin N) :
    eval (input p b P) (frame p w s i) = b s i := by
  rcases s with s|j
  · by_cases hi : i = p s
    · simp [frame,hi,hp]
    · simp [frame,hi,input]
  · simp [frame,hw]

include hp hw in
theorem eval_matrix :
    (aeval (R := ℂ) (input p b P)).toRingHom.mapMatrix (matrix p w e) = columns e b := by
  ext i j
  exact eval_frame p w b P hp hw (e j) i

include hp hw in
theorem eval_model :
    map (eval (input p b P)) (model p w e) = changeBy e (columns e b) P.val := by
  let f := aeval (R := ℂ) (input p b P)
  change mapAlgHom f _ = _
  have h : f.toRingHom.mapMatrix (matrix p w e) = columns e b :=
    eval_matrix p w e b P hp hw
  have hx : P.val = ∑ i, (allowedBasis m).repr P i • (allowedBasis m i).val := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using
      (congrArg (fun x : Allowed m => x.val) ((allowedBasis m).sum_repr P)).symm
  rw [model,map_sum,hx,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,changeBy_map,h,map_smul,smul_eq_C_mul,mapAlgHom_apply,map_C]
  change C (eval (input p b P) (X (.inr i))) * _ = _
  rw [eval_X]
  rfl

theorem parametrize {F : CubicPolynomial N} (hF : F.IsHomogeneous 3)
    (h : Incidence F m) :
    ∃ (p : Six → Fin N) (w : Fin m → Fin N) (x : Free p m → ℂ),
      ∀ d, eval x (coefficients (model p w e) d) = coefficients F d := by
  obtain ⟨b,p,w,hp,hw,h⟩ := h
  obtain ⟨P,hP⟩ := image e b F hF h
  refine ⟨p,w,input p b P,?_⟩
  intro d
  rw [coefficients,← coeff_map,eval_model p w e b P hp hw,hP]
  rfl

end NcCubic.Paper.Generic
