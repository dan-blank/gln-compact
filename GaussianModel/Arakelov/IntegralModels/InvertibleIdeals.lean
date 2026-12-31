import GaussianModel.Arakelov.FlagBundles.ChernRoots
import GaussianModel.Varieties.CycleClasses.BaseChange
import GaussianModel.Arakelov.Statement.ZerosAndHeights

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Flag
open RamanujanBound RamanujanBound.Variety Function GaussianCohomology GaussianVarieties GaussianVarieties.Statement GaussianFoundations.Laurent Filter Finset Topology
open CategoryTheory hiding Over Free
open Weil (obj image degree form toH)
open ClassSpace (ord)
open IsNilpotent (exp)
open MvPolynomial (aeval IsHomogeneous)
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {γ : Germs F R} {X : Factor} {ι J : Type} [Fintype ι] [Fintype J]

theorem exists_degree (g : (obj X).var.G) : ∃ n : ℤ, g = n • degree (𝟙 (obj X)) := ⟨g (), funext fun _ => (mul_one (g ())).symm⟩

theorem form_surjective : Surjective (aeval (R := Qbar) (form (𝟙 (obj X)))) := (obj X).e.surjective.forall.2 fun f => ⟨_, Weil.aeval_rename_snd _ f⟩

theorem ker_form : RingHom.ker (aeval (R := Qbar) (form (𝟙 (obj X)))) = .span (MvPolynomial.map (Int.castRingHom Qbar) '' X.eqs) := by
  refine le_antisymm (fun p m => ?_) (Ideal.span_le.2 (Set.forall_mem_image.2 fun f m => (MvPolynomial.aeval_map_algebraMap Qbar _ f).trans ((obj X).e.aeval_system () f m)))
  let π := Ideal.Quotient.mkₐ Qbar (.span (MvPolynomial.map (Int.castRingHom Qbar) '' X.eqs))
  let ψ : X.blocks.Poly Qbar →ₐ[Qbar] _ := aeval fun s => π (MvPolynomial.X s.2)
  have le := Blocks.ideal_le_ker (φ := ψ) fun _ f m => by
    simp only [ψ, MvPolynomial.aeval_X]
    exact (Weil.map_aeval_int π _ f).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨f, m, (MvPolynomial.aeval_X_left_apply _).symm.trans (MvPolynomial.aeval_map_algebraMap Qbar _ f)⟩))
  let φ := (obj X).e.desc ψ le
  have : φ.comp (aeval (form (𝟙 (obj X)))) = π := MvPolynomial.algHom_ext fun j => 
    (congrArg φ (MvPolynomial.aeval_X ..)).trans (((obj X).e.desc_reduce ψ le (.X ⟨(), j⟩)).trans (MvPolynomial.aeval_X ..))
  exact Ideal.Quotient.eq_zero_iff_mem.1 (congr($this p).symm.trans ((congrArg φ m).trans (map_zero _)))

variable (X J) in
structure Base where
  deg : ℕ
  val : J → MvPolynomial X.Var Qbar
  homogeneous (j) : (val j).IsHomogeneous deg

namespace Base
variable (B : Base X J)

def toForm (j : J) : (obj X).var.Form := ⟨_, _, Weil.aeval_mem (Weil.form_mem (𝟙 _)) (B.homogeneous j)⟩

abbrev ideal := Ideal.span (.range fun j => (B.toForm j).val)

theorem exists_value (w : (obj X).Pt) : ∃ t ≠ 0, ∀ {n} {p : MvPolynomial X.Var Qbar}, p.IsHomogeneous n → w.eval (aeval (form (𝟙 _)) p) = t ^ n * aeval (image (𝟙 _) w).1.rep p := by
  obtain ⟨t, e⟩ := Weil.on_image (𝟙 _) w; obtain ⟨j, n⟩ := Weil.exists_value (𝟙 _) w
  exact ⟨t, left_ne_zero_of_mul (e j ▸ n), fun h => by rw [MvPolynomial.comp_aeval_apply, show (fun j => w.eval (form (𝟙 _) j)) = _ from funext e, Weil.aeval_smul h]⟩

end Base

variable (R) in
def Scales (I : Ideal (obj X).var.A) (y : ClassSpace (obj X).var R) : Prop :=
  (obj X).var.Homog I ∧ ∀ (K L : Ideal _) [(obj X).var.Homog K] [(obj X).var.Homog L], L = K * I → ord R ((obj X).var.O.sub L) = ord R ((obj X).var.O.sub K) * y

variable {J : ι → Type} [∀ i, Fintype (J i)] (B : ∀ i, Base X (J i)) (a : ι → ℝ)

abbrev powers (n : ℕ) := ∏ i, (B i).ideal ^ ⌈a i * n⌉₊

instance (n) : (obj X).var.Homog (powers B a n) := 
  Finset.prod_induction _ _ (fun _ _ _ _ => inferInstance) (Ideal.one_eq_top (R := (obj X).var.A) ▸ inferInstance) fun _ _ => inferInstance

end Arakelov.Flag
