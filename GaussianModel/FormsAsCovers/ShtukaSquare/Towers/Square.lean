import GaussianModel.FormsAsCovers.ShtukaSquare.Towers.RationalValues
import GaussianModel.FormsAsCovers.ShtukaSquare.Towers.ThetaHodgeClass
import GaussianModel.FormsAsCovers.ShtukaSquare.Density.Square
import GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Product

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Variety Filter Topology
open Grand.Volume (tail)
open scoped Pointwise Grand.Volume

section
variable {K F G : Type} [OpField K] [OpField F] [OpField G] [Consts K F] {Λ : ℝ}
theorem tail_single_le (p : 0 < Λ) (z : F) (c : K) : Λ * tail K Λ {z} ≤ 1 - ‖c‖ + Λ * ‖z * Variety.emb K F c‖ := by
  have : Volume.corank K {z} (ideal K (z * Variety.emb K F c)) ≤ 1 - ‖c‖ := ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (Laurent.rank_le_one c)) <| by
    simpa [QuaternionForms.Mx.rk_unit, Volume.sp] using Rk_le_of_relations (V := fun _ : Unit => z) (Y := ideal K (z * Variety.emb K F c)) (c := .of fun _ _ => c) (by simp)
  grw [Volume.tail_le p _ (z * Variety.emb K F c), this, mul_add, mul_div_cancel₀ _ p.ne']

theorem isSquare_of [Consts K G] [Consts F G] [Serves K F] {y : F →ₒ G} (ye : ∀ a, y (Variety.emb K F a) = Variety.emb K G a)
    (xe : ∀ a, Variety.emb F G (Variety.emb K F a) = Variety.emb K G a) (h : ∀ Λ > 0, ∀ z c, Λ * tail K Λ {z} ≤ 1 - ‖c‖ + Λ * ‖y z * Variety.emb F G c‖) : IsSquare K y := by
  refine ⟨ye, xe, fun S f Λ p => ?_⟩
  lift S to Finset F using f
  obtain rfl | ⟨o, m⟩ := S.eq_empty_or_nonempty
  · simp [excess_eq_zero]
  lift o to S using m
  have : Nonempty S := ⟨o⟩
  have one (z : F) : tail K Λ {z} ≤ tail F Λ {y z} := Volume.le_tail p fun w => le_of_forall_pos_le_add fun ε q => by
    obtain ⟨c, l, d⟩ := exists_relations (K := F) (V := fun _ : Unit => y z) (Y := ideal F w) (t := Volume.corank F {y z} (ideal F w) + Λ * ε) <| by
      rw [Set.range_const, ← Finset.coe_singleton]; exact (ENNReal.lt_ofReal_iff_toReal_lt Volume.Rk_finsetSpan_ne_top).2 (lt_add_of_pos_right _ (mul_pos p q))
    obtain ⟨u, e⟩ : w ∣ y z * Variety.emb F G (c () ()) := by simpa using d ()
    have := h Λ p z (c () ())
    grw [e, rank_mul_le_left] at this
    replace l : 1 - (Volume.corank F {y z} (ideal F w) + Λ * ε) < ‖c () ()‖ := by simpa [QuaternionForms.Mx.rk_unit] using l
    field_simp; linarith
  obtain ⟨e, mul, pos, apart⟩ : ∃ e : S → S → K, (∀ i j k l, e i j * e k l = if j = k then e i l else 0) ∧ 0 < ‖e o o‖ ∧ ∀ s ∈ S, s ⫫ Variety.emb K F (e o o) := by
    obtain ⟨e, mul, -, r⟩ := Laurent.exists_matrix_units K S
    obtain ⟨g, a⟩ := Volume.exists_sep {Variety.emb K F (e o o)} S
    exact ⟨g • e, by simp [← smul_mul', mul], by rw [Pi.smul_apply, Pi.smul_apply, rank_smul, r]; positivity, fun s m => a.symm s m _ (by simp)⟩
  have sep : Volume.Sep S {Variety.emb K F (e o o)} := by simpa [Volume.Sep]
  have sm {K F : Type} [OpField K] [OpField F] [Consts K F] (a : K) (s : F) : MulOpposite.op a • s = s * Variety.emb K F a := rfl
  have comm (s : S) := (apart s s.2).commute.eq
  refine le_of_mul_le_mul_left ((Volume.le_tail_smul p sep.symm).trans <| (Volume.tail_mono (Volume.finsetSpan_le.2 ?_)).trans <| (one (∑ s : S, s * Variety.emb K F (e o s))).trans <|
    (Volume.tail_mono (Volume.finsetSpan_le.2 ?_)).trans <| (Volume.tail_const_le (S := S.image y) (e := Variety.emb K F (e o o)) p (by simpa [xe, ye] using Powers.sep_image y sep)).trans_eq
      (by simp [tail])) (by simpa using pos)
  · refine Finset.forall_mem_image.2 fun s m => ?_
    rw [Volume.sp, Finset.coe_singleton]
    exact Submodule.mem_span_singleton.2 ⟨.op (e ⟨s, m⟩ o), by
      simp only [sm, Finset.sum_mul, mul_assoc, ← map_mul, mul]; simp [apply_ite, comm ⟨s, m⟩]⟩
  simp only [Finset.mem_singleton, forall_eq, map_sum]
  refine Submodule.sum_mem _ fun s _ => ?_
  convert Submodule.smul_mem (Volume.sp F _) (.op (Variety.emb K F (e o s))) (Submodule.subset_span (Finset.smul_mem_smul_finset (a := Variety.emb F G (Variety.emb K F (e o o)))
    (Finset.mem_image_of_mem y s.2))) using 1
  simp only [sm, smul_eq_mul, xe, ← ye, ← map_mul y]; rw [← comm, mul_assoc, ← map_mul, mul, ite_eq_left rfl]

theorem exists_fixed_best {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] (k : SubField Ω) [Volume.Exact k] (x : Op Ω →ₒ G) (z : G) (p : 0 ≤ Λ) : ∃ Z : Ω.Sub Unit,
    (∀ b c, b.range = Z → 1 - ‖b‖ + Λ * ‖z * x b‖ ≤ 1 - ‖c‖ + Λ * ‖z * x c‖) ∧ ∀ σ : SitedFieldEmbedding Ω Ω, (∀ c, ‖z * x (OpHom.ofFEmb σ c)‖ = ‖z * x c‖) → σ Z = Z := by
  obtain ⟨ψ, e⟩ := OpHom.ofFEmb_bijective.2 ((toOp G).comp x)
  let f (Z : Ω.Sub Unit) := GaussianFoundations.rk Z - Λ * exc (ψ Z) (toOp G z).ker
  have val (c : Op Ω) : f c.range = ‖c‖ - Λ * ‖z * x c‖ := by
    simp only [f, ← range_ofFEmb, Volume.exc_range_ker_eq_norm_mul, e, OpHom.comp_apply, ← map_mul]; exact congrArg₂ (· - Λ * ·) rfl (norm_hom (toOp G).toRingHom _)
  let S : Super (Ω.Sub Unit) := ⟨fun _ => True, f, ⟨⊥, trivial⟩, by simp, by simp, fun {a b} _ _ => by
    have := Hulls.excess_submodular₄ (ψ a) (toOp G z).ker (ψ b) (toOp G z).ker
    rw [sup_idem, inf_idem, show ψ a ⊔ ψ b = ψ (a ⊔ b) by simp, show ψ a ⊓ ψ b = ψ (a ⊓ b) by simp] at this
    simp only [f]; nlinarith [rk_sup_add_inf a b], ⟨1, fun Z _ => (sub_le_self _ (mul_nonneg p (exc_nonneg ..))).trans (by simpa using GaussianFoundations.rk_mono (le_top (a := Z)))⟩,
    fun b => by 
      have c : Continuous fun Z : (lin G).Sub Unit => exc Z (toOp G z).ker := by fun_prop
      have r : Continuous fun Z : Ω.Sub Unit => GaussianFoundations.rk Z := by fun_prop
      simpa only [true_and] using isClosed_le (continuous_const (y := b)) (g := f) (r.sub (continuous_const.mul (c.comp ψ.isometry.continuous)))⟩
  have eq := S.H_eq 0
  have d (Z) : S.d Z = f Z := rfl
  refine ⟨S.best 0, fun b c e => by rw [← e] at eq; linarith [S.le_H (x := c.range) trivial 0, d c.range, d b.range, val b, val c], fun σ h =>
    eq_of_le_of_rk_le (S.le_best trivial ?_) (σ.rk_eq _).ge⟩
  have : Volume.Exact (⊤ : SubField Ω) := ⟨(Volume.Exact.packings (k := k)).mono le_top, (Volume.Exact.exchanges (k := k)).mono le_top le_rfl⟩
  obtain ⟨c, e⟩ : ∃ c : Op Ω, c.range = S.best 0 := ⟨_, (Volume.exists_range ⊤ trivial).choose_spec⟩
  rw [Super.gap, eq, d, d, ← e, ← range_ofFEmb, val, val, h]; simp
end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} (M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A)
local notation "𝔽" => Op (Sht (matrices L) n)

structure HodgeSquare where
  F : Type
  [field : OpField F]
  [consts : Consts (Op (ground 𝓖).k.lin) F]
  [consts' : Consts M.X.F F]
  [serves : Serves (Op (ground 𝓖).k.lin) F]
  y : M.X.F →ₒ F
  isSquare : IsSquare (Op (ground 𝓖).k.lin) y
  ext {φ ψ : F →ₒ F} : (∀ s, φ (y s) = ψ (y s)) → (∀ s, φ (Variety.emb M.X.F F s) = ψ (Variety.emb M.X.F F s)) → φ = ψ
  swap : ∃ φ : F →ₒ F, (∀ s, φ (y s) = Variety.emb M.X.F F s) ∧ ∀ s, φ (Variety.emb M.X.F F s) = y s
  act (g : 𝔾 × 𝔾) : ∃ φ : F →ₒ F, (∀ s, φ (y s) = y (M.acts.hom g.1 s)) ∧ ∀ s, φ (Variety.emb M.X.F F s) = Variety.emb M.X.F F (M.acts.hom g.2 s)
  root (c : {c : ℚ // 0 < c}) : ∃ φ : F →ₒ F, (∀ s, φ (y s) = y (M.root c s)) ∧ ∀ s, φ (Variety.emb M.X.F F s) = Variety.emb M.X.F F (M.root c s)
attribute [instance] HodgeSquare.field HodgeSquare.consts HodgeSquare.consts' HodgeSquare.serves

open Blur.Dense Blur.Dense.SquareField in
theorem consts_le_sq : (genericPair L n).B.consts L ≤ SquareField.field L n := by
  rintro _ _ _ ⟨C, -, rfl⟩; exact SubField.sup_left ⟨Sht.const _ n C, trivial, (genericPair L n).x.emb_const C⟩

instance : Products (Dense.SquareField L n) := (Volume.Exact.hasProducts _ consts_le_sq).lin

open Blur.Dense Blur.Dense.SquareField OpHom in
theorem serves_sq : letI : Consts (Op (ground 𝓖).k.lin) (Op (SquareField L n)) := ⟨(ofFEmb (snd L n)).comp (Variety.emb _ 𝔽)⟩; Serves (Op (ground 𝓖).k.lin) (Op (SquareField L n)) := by
  let _ : Consts (Op (ground 𝓖).k.lin) (Op (SquareField L n)) := ⟨(ofFEmb (snd L n)).comp (Variety.emb _ 𝔽)⟩
  refine ⟨fun g T s c f => ?_⟩
  obtain ⟨θ, u, l, e⟩ := Serves.out (K := Op ((genericPair L n).B.consts L).lin) g T (fun i => ofFEmb (SquareField.field L n).incl (s i)) c f
  obtain ⟨C, -, k⟩ := (Volume.const_iff ((genericPair L n).B.consts L)).2 ⟨θ, rfl⟩
  obtain ⟨b, eq⟩ := (range_graph_iff (genericPair L n).x.emb (y := Variety.emb _ _ θ)).1 ⟨Sht.const _ n C, trivial, ((genericPair L n).x.emb_const C).trans k⟩
  obtain ⟨a, rfl⟩ := (Volume.const_iff (ground 𝓖).k (x := b)).1 <| (ground 𝓖).const ⟨C, trivial, (genericPair L n).x.emb.isometry.injective <|
    (((genericPair L n).x.emb_const C).trans k).trans (by rw [← eq, graph_ofFEmb])⟩
  replace eq : ofFEmb (SquareField.field L n).incl (Variety.emb _ (Op (SquareField L n)) a) = Variety.emb _ _ θ :=
    .trans (Op.graph_inj.1 ((graph_ofFEmb ..).trans ((congrArg _ (graph_ofFEmb (snd L n) _)).trans ((incl_snd _).trans (graph_ofFEmb ..).symm)))) eq
  exact ⟨a, isUnit_iff_rank.2 (by simpa [isUnit_iff_rank.1 u] using congrArg norm eq),
    (Variety.emb _ (Op (SquareField L n))).lies_iff.1 ((ofFEmb (SquareField.field L n).incl).lies_iff.1 (eq ▸ (OpHom.lies_iff _).2 l)),
    fun i => (ofFEmb (SquareField.field L n).incl).injective (by
      change ofFEmb _ (Variety.emb _ (Op (SquareField L n)) a * _) = ofFEmb _ (_ * Variety.emb _ (Op (SquareField L n)) a)
      rw [map_mul, map_mul, map_smul, eq]; exact e i)⟩

end FormsAsCovers.Blur.True
