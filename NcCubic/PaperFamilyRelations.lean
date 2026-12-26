/- Explicit generators of the degree-two first syzygies, first on
the closed fibres. -/
module
public import NcCubic.PaperFamilyRegular
public import NcCubic.Geometry.HomogeneousProjection

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial
variable {N : ℕ} {A B K : Type*} [CommRing A] [CommRing B] [Field K]

abbrev Squares (N : ℕ) (A : Type*) := Fin N → Fin N → A

def relation (F : Form N A) (w : Squares N A) (i : Fin N) :=
  ∑ a, C (w a i - w i a) * pderiv a F

theorem relation_base (F : Form N A) (w : Squares N A) (f : A →+* B) (i : Fin N) :
    map f (relation F w i) =
      relation (map f F) (fun a b => f (w a b)) i := by
  simp only [relation,map_sum,map_mul,map_C,map_sub,pderiv_map]

theorem relation_homogeneous {F : Form N A} (hF : F.IsHomogeneous 3)
    (w : Squares N A) (i : Fin N) : (relation F w i).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ (fun _ _ => hF.pderiv.C_mul _)

theorem relation_satisfies (F : Form N A) (w : Squares N A) :
    ∑ i, relation F w i * pderiv i F = 0 := by
  simp only [relation,map_sub,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  rw [sub_eq_zero,Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _

theorem Equation.field_relation (F : Equation N K) (q : Fin N → Form N K)
    (hq : ∀ i, (q i).IsHomogeneous 2) (hz : ∑ i, q i * pderiv i F.form = 0) :
    ∃ w : Squares N K, relation F.form w = q := by
  let g := fun i => pderiv i F.form
  have hg : ∀ i, (g i).IsHomogeneous 2 := fun i => F.homogeneous.pderiv
  have hh := (Koszul.isH1Regular_iff_forall g).mp F.gradient_regular q hz
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hh
  have he (i : Fin N) : ∑ a, (b (a,i) - b (i,a)) * g a = q i := by
    change ∑ xy : Fin N × Fin N, b xy • (Pi.single xy.2 (g xy.1) - Pi.single xy.1 (g xy.2)) = q at hb
    have hi := congrFun hb i
    simp only [Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,
      smul_eq_mul,Pi.single_apply,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib] at hi
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hi
    rw [Finset.sum_comm (f := fun x y => if i = x then b (x,y) * g y else 0)] at hi
    simpa only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,← Finset.sum_sub_distrib,
      ← sub_mul] using hi
  refine ⟨fun a b' => constantCoeff (b (a,b')),?_⟩
  funext i
  have hd := congrArg (homogeneousComponent 2) (he i)
  rw [map_sum,homogeneousComponent_eq_self (hq i)] at hd
  simp_rw [Geometry.GradedKoszul.homogeneousComponent_mul_same_degree (hg _)] at hd
  simpa only [← constantCoeff_eq,map_sub,relation] using hd

end NcCubic.Paper.Family
