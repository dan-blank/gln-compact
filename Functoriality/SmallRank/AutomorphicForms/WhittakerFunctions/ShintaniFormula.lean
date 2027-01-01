import Functoriality.SmallRank.LFunctions.RankinSelbergGL2.Statements
import Functoriality.SmallRank.Adeles.ThetaSums.MirabolicUnfolding
import Functoriality.SmallRank.LFunctions.EulerProducts.ProductHaarMeasure
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Functoriality.SmallRank.Adeles.ThetaSums.FiniteFourierTransform
import Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.CasselmanShalika
import Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.PrincipalSeries
import Functoriality.SmallRank.LFunctions.RankinSelbergGL2.Statements
import Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL
open SymplecticTransfer (qv unif residueCard_pos₃ residueCard_ne_zero₄ one_lt_residueCard₇ norm_unif_zpow)
open AdelicSymplecticBasics (Fv)
variable {K : Type} [Field K] [NumberField K] {v : Pl K}
def trivialSquareIntegrableRep (ι : Type) [Fintype ι] [DecidableEq ι] [Unique ι] (v : Pl K) : SymplecticTransfer.SqInt v ι where
  V := ℂ
  π := 1
  smooth := fun ξ => by simp
  irr := ⟨inferInstance, fun W _ => eq_bot_or_eq_top W⟩
  ip := innerₛₗ ℂ
  ip_pos := fun x hx => by
    show 0 < RCLike.re (inner ℂ x x)
    rw [inner_self_eq_norm_sq]; have := norm_pos_iff.2 hx; positivity
  ip_symm := fun x y => by simp [mul_comm]
  ip_inv := fun g x y => by simp
  sq := fun x y => by
    have h1 := (SymplecticTransfer.normalizedHaar_spec_of_isCompact_isOpen (H := GL ι (Fv K v)) SymplecticTransfer.integralGLSubgroup_compact SymplecticTransfer.integralGLSubgroup_open ⟨1, one_mem _⟩).2
    have hS : {g : GL ι (Fv K v) | ‖g.val.det‖ = 1} ⊆ (SymplecticTransfer.IntegralGLSubgroup v ι : Set (GL ι (Fv K v))) := fun g hg => by
      refine SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, hg⟩
      have hd : ‖g.val default default‖ = 1 := by simpa [Matrix.det_unique] using hg
      rw [Subsingleton.elim i default, Subsingleton.elim j default, hd]
    have h2 : SymplecticTransfer.normalizedHaar _ (SymplecticTransfer.IntegralGLSubgroup v ι : Set (GL ι (Fv K v))) {g : GL ι (Fv K v) | ‖g.val.det‖ = 1} ≤ 1 :=
      (measure_mono hS).trans h1.le
    show ∫⁻ g in {g : GL ι (Fv K v) | ‖g.val.det‖ = 1}, ‖(innerₛₗ ℂ x) y‖ₑ ^ 2 ∂(SymplecticTransfer.normalizedHaar _ (SymplecticTransfer.IntegralGLSubgroup v ι : Set (GL ι (Fv K v)))) < ⊤
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top) (h2.trans_lt ENNReal.one_lt_top)
instance uqB (n : ℕ) (i : Fin (borel n).r) : Unique ((borel n).B i) := ⟨⟨⟨i, rfl⟩⟩, fun a => Subtype.ext a.2⟩
def tF (n : ℕ) (v : Pl K) : SymplecticTransfer.Fam n v := ⟨borel n, fun i => trivialSquareIntegrableRep _ v⟩
theorem unr_tF (n : ℕ) : (tF n v).Unr := ⟨Function.injective_id, fun i k hk => rfl⟩
theorem trivialFamily_isSatake_one (n : ℕ) : (tF n v).IsSat fun _ => 1 := fun i g hg => by
  show (1 : _) = _
  simp
theorem tF_y_one_eq_cpow_neg (n : ℕ) (z : Fin n → ℂ) : (tF n v).y (fun _ => 1) z = fun a => (qv v : ℂ) ^ (-z a) := funext fun a => by
  show 1 * _ = _
  rw [one_mul]; rfl
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
section
open NumberField Matrix Filter Topology
open scoped TensorProduct
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer (qv unif residueCard_pos₃ residueCard_ne_zero₄ one_lt_residueCard₇ norm_unif_zpow rt FSmooth)
open AdelicSymplecticBasics (Fv)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {v : Pl K}
theorem map_scal {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (f : ∀ i, V i →ₗ[ℂ] V i) (c : ι → ℂ) (h : ∀ i, f i = c i • LinearMap.id) (x : ⨂[ℂ] i, V i) :
    PiTensorProduct.map f x = (∏ i, c i) • x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    rw [map_smul, PiTensorProduct.map_tprod, smul_comm]
    congr 1
    simp only [h, LinearMap.smul_apply, LinearMap.id_apply]
    exact MultilinearMap.map_smul_univ _ _ _
  | add a b ha hb => rw [map_add, ha, hb, smul_add]
section
variable (χ : Cusp K (Fin 1)) (u : Fin 2 → ℂ)
def TensorLineEquiv (e₁ : (χ.loc v).Y ≃ₗ[ℂ] ℂ) : (⨂[ℂ] i, (sig χ u v i).Y) ≃ₗ[ℂ] ℂ :=
  (PiTensorProduct.congr fun i => e₁).trans (PiTensorProduct.constantBaseRingEquiv _ ℂ).toLinearEquiv
end
section
variable {χ : Cusp K (Fin 1)} {u : Fin 2 → ℂ} {μ : (Fv K v)ˣ →* ℂˣ} (hπ : ∀ (g : GLv (Fin 1) v) y, (χ.loc v).π g y = (μ (Matrix.GeneralLinearGroup.det g) : ℂ) • y)
  (e₁ : (χ.loc v).Y ≃ₗ[ℂ] ℂ) (e₂ : (tF 2 v).Y ≃ₗ[ℂ] ℂ)
def characterOfDet₂ (μ : (Fv K v)ˣ →* ℂˣ) (g : GLv (Fin 2) v) : ℂˣ := μ (Matrix.GeneralLinearGroup.det g)
def Th (e₁ : (χ.loc v).Y ≃ₗ[ℂ] ℂ) (e₂ : (tF 2 v).Y ≃ₗ[ℂ] ℂ) (μ : (Fv K v)ˣ →* ℂˣ) :
    (GLv (Fin 2) v → ⨂[ℂ] i, (sig χ u v i).Y) →ₗ[ℂ] (GLv (Fin 2) v → (tF 2 v).Y) where
  toFun f g := e₂.symm (((characterOfDet₂ μ g)⁻¹ : ℂˣ) * TensorLineEquiv χ u e₁ (f g))
  map_add' f f' := by funext g; simp [mul_add]
  map_smul' c f := by
    funext g; simp [mul_left_comm]
    exact map_smul e₂.symm c _
end
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
