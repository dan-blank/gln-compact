import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part17
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Splitting.OpenComplement

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
open scoped Classical
section
variable {Q X A : Type} [Group Q] [MulAction Q X] [CommGroup A]
def M2c (F : Q → X → A) : Prop := ∀ g h x, F (g * h) x = F g x * F h (g⁻¹ • x)
variable {F G : Q → X → A} (f : M2c F)
include f
theorem m2_c1 (x) : F 1 x = 1 := by simpa using f 1 1 x
theorem m2_ci (g x) : F g⁻¹ x * F g (g • x) = 1 := by simpa [m2_c1 f] using (f g⁻¹ g x).symm
theorem cocycle_conj_eq_smul {g d : Q} {x : X} (h : d⁻¹ • g • x = g • x) : F (g⁻¹ * d * g) x = F d (g • x) := by
  rw [mul_assoc, f, f, inv_inv, h, mul_left_comm, m2_ci f, mul_one]
theorem cocycle_pow_eq_one {c : Q} (h : F c = 1) (n : ℕ) (x) : F (c ^ n) x = 1 := by
  induction n with
  | zero => rw [pow_zero, m2_c1 f]
  | succ n i => rw [pow_succ, f, i, h, one_mul, Pi.one_apply]
end
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q)
theorem m2_rel {D : Type} [Group D] (u v : Fin 1 → D) (w : Fin (r + 1) → D) : CuspidalExtension.rel u v w = 1 ↔ w 0 = (u 0 * v 0 * (u 0)⁻¹ * (v 0)⁻¹)⁻¹ * (List.ofFn fun i : Fin r => w i.succ).prod⁻¹ := by
  rw [CuspidalExtension.rel, List.ofFn_succ (f := w), List.prod_cons, List.ofFn_succ, List.ofFn_zero, List.prod_singleton, mul_eq_one_iff_inv_eq, eq_mul_inv_iff_mul_eq, eq_comm]
theorem m2_cs {D : Type} [Group D] (u v : D) (w : Fin r → D) : CuspidalExtension.rel (fun _ : Fin 1 => u) (fun _ => v) (Fin.cons ((u * v * u⁻¹ * v⁻¹)⁻¹ * (List.ofFn w).prod⁻¹) w : Fin (r + 1) → D) = 1 := (m2_rel _ _ _).2 rfl
theorem m2_top (H : Subgroup Y.Q) (c : IsClosed (H : Set Y.Q)) (a : S.a 0 ∈ H) (b : S.b 0 ∈ H) (h : ∀ i : Fin r, S.c i.succ (ofAdd 1) ∈ H) (x) : x ∈ H := by
  have : Pf Y.Q := {}
  refine closure_minimal ((Subgroup.closure_le H).2 ?_) c (S.dense x)
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact Subsingleton.elim 0 i ▸ a
  · exact Subsingleton.elim 0 i ▸ b
  refine Fin.cases ?_ h i
  show S.c 0 (ofAdd 1) ∈ H
  rw [(m2_rel _ _ _).1 S.one]
  exact mul_mem (inv_mem (mul_mem (mul_mem (mul_mem a b) (inv_mem a)) (inv_mem b))) (inv_mem (list_prod_mem (List.forall_mem_ofFn_iff.2 h)))
theorem m2_sh {X : Type} [MulAction Y.Q X] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul Y.Q X] (α β : X → Multiplicative ℤ_[p]) :
    ∃ F : Y.Q → X → Multiplicative ℤ_[p], M2c F ∧ Continuous F ∧ F (S.a 0) = α ∧ F (S.b 0) = β ∧ ∀ i : Fin r, F (S.c i.succ (ofAdd 1)) = 1 := by
  have : Pf Y.Q := {}
  have := (padicPowersInProPGroups_holds p).1
  have : Pf (X → Multiplicative ℤ_[p]) := {}
  let D := (X → Multiplicative ℤ_[p]) ⋊[mulAutArrow] Y.Q
  let q : D ≃ _ × _ := SemidirectProduct.equivProd
  let _ := q.topologicalSpace
  have c1 : Continuous fun e : D => e.left := q.homeomorph.continuous.fst
  have c2 : Continuous fun e : D => e.right := q.homeomorph.continuous.snd
  have c : Continuous fun z : Y.Q × (X → Multiplicative ℤ_[p]) => mulAutArrow z.1 z.2 := continuous_pi fun x =>
    (continuous_prod_of_discrete_right.2 fun y => continuous_apply y : Continuous fun w : (X → Multiplicative ℤ_[p]) × X => w.1 w.2).comp (continuous_snd.prodMk (continuous_fst.inv.smul continuous_const))
  have : Pf D :=
    { continuous_mul := continuous_induced_rng.2 ((c1.fst'.mul (c.comp (c2.fst'.prodMk c1.snd'))).prodMk (c2.fst'.mul c2.snd'))
      continuous_inv := continuous_induced_rng.2 ((c.comp (c2.inv.prodMk c1.inv)).prodMk c2.inv)
      toCompactSpace := q.homeomorph.symm.compactSpace
      toTotallyDisconnectedSpace := q.homeomorph.symm.totallyDisconnectedSpace }
  have pp : CuspidalExtension.IsProPGroup₃ p (X → Multiplicative ℤ_[p]) := Pp_of_pow_prime_pow_mem_nhds fun x O o => by
    have : Tendsto (fun k : ℕ => x ^ p ^ k) atTop (nhds 1) := tendsto_pi_nhds.2 fun i => by
      have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)).mul_const (x i).toAdd
      rw [zero_mul] at this
      exact ((continuous_ofAdd.tendsto _).comp this).congr fun k => toAdd.injective (by simp)
    exact (this.eventually o).exists
  obtain ⟨s, ⟨s1, s2, s3⟩, -⟩ := surfaceUniversalProperty_holds p 1 (r + 1) Y.Q S D (MarkedExtensions₂.proP_of_extension_of_proP ⟨SemidirectProduct.inl, continuous_induced_rng.2 (Continuous.prodMk_left _)⟩ ⟨SemidirectProduct.rightHom, c2⟩ S.pro pp
    SemidirectProduct.rightHom_surjective fun y => (SetLike.ext_iff.1 SemidirectProduct.range_inl_eq_ker_rightHom y).symm) (fun _ => ⟨α, S.a 0⟩) (fun _ => ⟨β, S.b 0⟩)
    _ (m2_cs _ _ fun i => ⟨1, S.c i.succ (ofAdd 1)⟩)
  have ts : ∀ x, (s x).right = x := m2_top S ((SemidirectProduct.rightHom.comp s.toMonoidHom).eqLocus (.id _)) (isClosed_eq (c2.comp s.continuous) continuous_id)
    (congrArg SemidirectProduct.right (s1 0)) (congrArg SemidirectProduct.right (s2 0)) fun i => congrArg SemidirectProduct.right (s3 i.succ)
  refine ⟨fun x => (s x).left, fun g h x => ?_, c1.comp s.continuous, congrArg SemidirectProduct.left (s1 0), congrArg SemidirectProduct.left (s2 0), fun i => congrArg SemidirectProduct.left (s3 i.succ)⟩
  simp only [map_mul]
  exact congrArg (fun k => (s g).left x * (s h).left (k⁻¹ • x)) (ts g)
end ProPGrothendieck.CurveTowers.A.P
