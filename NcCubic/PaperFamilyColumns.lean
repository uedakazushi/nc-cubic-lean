/- The finite matrix for a degree-two relation among partials, using
only coefficient indices so that change of base is literal. -/
module
public import NcCubic.PaperFamilyPolynomialExact
public import NcCubic.PaperFamilyRelations

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial

abbrev Quad (N : ℕ) := {d : Fin N →₀ ℕ // d.degree = 2}
abbrev quadFintype (N : ℕ) : Fintype (Quad N) := (Finsupp.finite_of_degree_eq (σ := Fin N) 2).fintype
attribute [local instance] quadFintype

abbrev Slot (N : ℕ) := Fin N × Quad N
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B]

def row (x : Slot N → A) (i : Fin N) : Form N A :=
  ∑ d : Quad N, monomial d.val (x (i,d))

def coordinates (q : Fin N → Form N A) (t : Slot N) := (q t.1).coeff t.2.val

theorem row_homogeneous (x : Slot N → A) (i : Fin N) : (row x i).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ (fun d _ => isHomogeneous_monomial _ d.property)

theorem coordinates_row (x : Slot N → A) : coordinates (row x) = x := by
  classical
  funext t
  simp [coordinates,row,coeff_monomial,Subtype.val_inj]

theorem row_coordinates (q : Fin N → Form N A) (h : ∀ i, (q i).IsHomogeneous 2) :
    row (coordinates q) = q := by
  funext i
  apply MvPolynomial.ext
  intro d
  by_cases hd : d.degree = 2
  · exact congrFun (coordinates_row (coordinates q)) (i,⟨d,hd⟩)
  · rw [(row_homogeneous _ i).coeff_eq_zero hd,(h i).coeff_eq_zero hd]

theorem coordinates_base (f : A →+* B) (q : Fin N → Form N A) :
    f ∘ coordinates q = coordinates (fun i => map f (q i)) :=
  funext fun _ => (coeff_map _ _ _).symm

def columns (F : Form N A) (t : Slot N) := monomial t.2.val 1 * pderiv t.1 F

theorem columns_base (F : Form N A) (f : A →+* B) :
    (fun t => map f (columns F t)) = columns (map f F) := by
  funext t
  simp only [columns,map_mul,map_monomial,map_one,pderiv_map]

theorem columns_apply (F : Form N A) (x : Slot N → A) :
    evaluateColumns (columns F) x = ∑ i, row x i * pderiv i F := by
  simp only [evaluateColumns,Fintype.sum_prod_type,row,columns,Finset.sum_mul,
    ← mul_assoc,C_mul_monomial,mul_one]

def relationsSpace (F : Form N A) : Submodule A (Slot N → A) where
  carrier := {x | ∃ w : Squares N A, row x = relation F w}
  zero_mem' := ⟨0,by funext i; simp [row,relation]⟩
  add_mem' := by
    rintro x y ⟨w,hw⟩ ⟨v,hv⟩
    refine ⟨w + v,?_⟩
    funext i
    have he : row (x+y) i = row x i + row y i := by
      simp only [row,Pi.add_apply,map_add,Finset.sum_add_distrib]
    rw [he,hw,hv]
    simp only [relation,Pi.add_apply,add_sub_add_comm,map_add,add_mul,Finset.sum_add_distrib]
  smul_mem' := by
    rintro r x ⟨w,hw⟩
    refine ⟨r • w,?_⟩
    funext i
    have he : row (r • x) i = C r * row x i := by
      simp only [row,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,C_mul_monomial]
    rw [he,hw]
    simp only [relation,Pi.smul_apply,smul_eq_mul,← mul_sub,map_mul,Finset.mul_sum,mul_assoc]

end NcCubic.Paper.Family
