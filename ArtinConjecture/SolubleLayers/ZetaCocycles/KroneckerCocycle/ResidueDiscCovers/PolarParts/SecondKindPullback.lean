import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Defs
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Tower
noncomputable section
open NumberField Filter Topology Set
open scoped Matrix Real ComplexOrder
namespace ArtinSoluble.Z.K.ResidueDiscCover.PolarPartNumerator
open CMTypeData CMTypeData.TowerAvatar
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  {V V' : Set (n × X.Φ → ℂ)} {U U' : Set (n → Af k)} {G G' u u' : (n × X.Φ → ℂ) → ℂ} {F F' : (n → Af k) → ℂ_[p]} {κ : ℂ_[p]}
  {V₀ : Set (n' × X.Φ → ℂ)} {U₀ : Set (n' → Af k)}

variable (X V U) in
def Ch : Prop := ∃ L, tors L = X.M n ∧ ∃ c : Chart X.ι L, V = c.gen ∧ U = X.tube c

theorem Ch.tube : Ch X V U → X.IsTube U := fun ⟨L, t, c, _, e⟩ => ⟨L, t, c, e⟩

theorem Ch.mem (h : Ch X V U) {y} (hy : X.co y ∈ U) : emb X.Φ y ∈ V := by
  obtain ⟨L, t, c, rfl, rfl⟩ := h
  exact c.tube_subset_gen ((co_mem_tube t c y).1 hy)

theorem Ch.inter : Ch X V U → Ch X V' U' → Ch X (V ∩ V') (U ∩ U') := by
  rintro ⟨L, t, c, rfl, rfl⟩ ⟨L', t', c', rfl, rfl⟩
  obtain ⟨d, a, b⟩ := exists_inter t t' c c'
  exact ⟨_, tors_inf' t t', d, b.symm, a⟩

theorem co_mem {L} (t : tors L = X.M n) (c : Chart X.ι L) (y) : X.co y ∈ X.tube c ↔ ‖X.ι (normalisedValue c.H c.θ (emb X.Φ y))‖ = 1 :=
  (co_mem_tube t c y).trans (and_iff_right (t.ge ⟨y, rfl⟩))

theorem isChartFibreAndTube_of_iff {L} (t : tors L = X.M n) (c : Chart X.ι L) (o : IsClopen U) (hV : ∀ z, z ∈ V ↔ c.θ z ≠ 0)
    (hU : ∀ y, X.co y ∈ U ↔ ‖X.ι (normalisedValue c.H c.θ (emb X.Φ y))‖ = 1) : Ch X V U := by
  have o' := IsTube.isClopen ⟨L, t, c, rfl⟩
  refine ⟨L, t, c, ext hV, ext fun x => (dense_co (X := X)).induction_on x ?_ fun y => (hU y).trans (co_mem t c y).symm⟩
  simp only [iff_def]
  exact (isClosed_imp o.2 o'.1).inter (isClosed_imp o'.2 o.1)

theorem pol_pull {L₀ H₀ L H} (t₀ : tors L₀ = X.M n') (o₀ : IsPol L₀ H₀) (t : tors L = X.M n) (o : IsPol L H) (A : Matrix n n' k) :
    ∃ L' ≤ L₀, tors L' = X.M n' ∧ IsPol L' (H₀ + pullbackHermitianForm (mat X A) H) ∧ ∀ a ∈ L', mat X A *ᵥ a ∈ L := by
  obtain ⟨L', -, t', h⟩ := exists_into A t
  refine ⟨_, inf_le_left, tors_inf' t₀ t', ⟨o₀.lat.inf (t₀.trans t'.symm),
    o₀.pos.add_posSemidef (o.pos.posSemidef.mul_mul_conjTranspose_same _), fun a ha b hb => ?_⟩, fun a ha => h a ha.2⟩
  obtain ⟨m, e⟩ := o₀.even a ha.1 b hb.1
  obtain ⟨m', e'⟩ := o.even _ (h a ha.2) _ (h b hb.2)
  exact ⟨m + m', by simp [e, e', mul_add]⟩

theorem co_mat (A : Matrix n n' k) (y) : A.map (algebraMap k (Af k)) *ᵥ X.co y = X.co (A *ᵥ y) := by
  funext i; simp [CMTypeData.co, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

theorem Ch.pull (h₀ : Ch X V₀ U₀) (h : Ch X V U) (A : Matrix n n' k) :
    Ch X (V₀ ∩ (mat X A *ᵥ ·) ⁻¹' V) (U₀ ∩ (A.map (algebraMap k (Af k)) *ᵥ ·) ⁻¹' U) := by
  have cl := h₀.tube.isClopen.inter (h.tube.isClopen.preimage (f := (A.map (algebraMap k (Af k)) *ᵥ ·)) (by fun_prop))
  obtain ⟨L₀, t₀, c₀, rfl, rfl⟩ := h₀
  obtain ⟨L, t, c, rfl, rfl⟩ := h
  obtain ⟨L', le, t', o, h⟩ := pol_pull t₀ c₀.pol t c.pol A
  have i₀ : IsInt X.ι L' c₀.H c₀.θ := (c₀.down o.lat le).int
  refine isChartFibreAndTube_of_iff t' ⟨_, _, o, i₀.mul (c.int.comp _ h)⟩ cl (by simp [Chart.gen]) fun y => ?_
  simp only [mem_inter_iff, mem_preimage, co_mat, co_mem t₀, co_mem t, normalisedValue_mul, normalizedValue_comp_mulVec, mat_emb, map_mul, norm_mul]
  have a := c₀.int.le _ (t₀.ge ⟨y, rfl⟩)
  have b := c.int.le _ (t.ge ⟨A *ᵥ y, rfl⟩)
  exact ⟨by simp +contextual, fun e => ⟨a.antisymm (e.ge.trans (mul_le_of_le_one_right (norm_nonneg _) b)),
    b.antisymm (e.ge.trans (mul_le_of_le_one_left (norm_nonneg _) a))⟩⟩

variable (X V G u) in
def IsSecondKindIntegral : Prop := ∃ L H, tors L = X.M n ∧ IsPol L H ∧ ∃ θ ∈ theta L H, ∃ η : _ → ℂ, (∀ z, AnalyticAt ℂ η z) ∧
  (∀ a ∈ L, ∀ z, η (z + a) * θ z = (η z + u a * θ z) * θ (z + a)) ∧ ∀ z ∈ V, θ z ≠ 0 ∧ G z = η z / θ z

theorem isSecondKindIntegral_zero_iff_regular : IsSecondKindIntegral X V G 0 ↔ Reg X V G := by
  constructor
  · rintro ⟨L, H, t, o, θ, m, η, an, pe, e⟩
    refine ⟨L, t, _, o.add o, _, mul_mem_theta m m, η * θ, ⟨fun z => (an z).mul (m.1 z), fun a ha => ?_⟩,
      fun z hz => by simp [e z hz, mul_div_mul_right]⟩
    ext z
    rw [shift_mul, m.2 a ha, Pi.mul_apply, shift_apply, mul_assoc, pe a ha, mul_left_comm, ← shift_apply, m.2 a ha]; simp
  · rintro ⟨L, t, H, o, θ, m, η, m', e⟩
    exact ⟨L, H, t, o, θ, m, η, m'.1, fun a ha z => by rw [theta_add_period m ha, theta_add_period m' ha, Pi.zero_apply]; ring, e⟩

theorem IsSecondKindIntegral.subset (s : V' ⊆ V) : IsSecondKindIntegral X V G u → IsSecondKindIntegral X V' G u :=
  fun ⟨L, H, t, o, θ, m, η, an, pe, e⟩ => ⟨L, H, t, o, θ, m, η, an, pe, fun z h => e z (s h)⟩

theorem IsSecondKindIntegral.period : IsSecondKindIntegral X V G u → ∃ L, tors L = X.M n ∧ ∀ z ∈ V, ∀ z' ∈ V, z' - z ∈ L → G z' = G z + u (z' - z) := by
  rintro ⟨L, H, t, o, θ, m, η, an, pe, e⟩
  refine ⟨L, t, fun z hz z' hz' l => ?_⟩
  rw [(e z hz).2, (e z' hz').2, div_add' _ _ _ (e z hz).1, div_eq_div_iff (e z' hz').1 (e z hz).1]
  simpa using pe _ l z

theorem IsSecondKindIntegral.pull (A : Matrix n n' k) : Ch X V₀ U₀ → IsSecondKindIntegral X V G u →
    IsSecondKindIntegral X (V₀ ∩ (mat X A *ᵥ ·) ⁻¹' V) (fun z => G (mat X A *ᵥ z)) fun z => u (mat X A *ᵥ z) := by
  rintro ⟨L₀, t₀, c, rfl, -⟩ ⟨L, H, t, o, θ, m, η, an, pe, e⟩
  obtain ⟨L', le, t', o', h⟩ := pol_pull t₀ c.pol t o A
  refine ⟨_, _, t', o', _, mul_mem_theta (theta_anti le c.int.mem) (comp_mem_theta m _ h), fun z => c.θ z * η (mat X A *ᵥ z),
    fun z => (c.int.mem.1 z).mul ((an _).comp ((mat X A).mulVecLin.toContinuousLinearMap.analyticAt z)), fun a ha z => ?_, fun z hz => ?_⟩
  · simp only [Pi.mul_apply, Matrix.mulVec_add]
    linear_combination c.θ z * c.θ (z + a) * pe _ (h a ha) (mat X A *ᵥ z)
  · simp [e (mat X A *ᵥ z) hz.2, mul_div_mul_left, show c.θ z ≠ 0 from hz.1]

theorem limit_pull (h₀ : Ch X V₀ U₀) (h : X.IsLimit U F) (A : Matrix n n' k) :
    X.IsLimit (U₀ ∩ (A.map (algebraMap k (Af k)) *ᵥ ·) ⁻¹' U) fun x => F (A.map (algebraMap k (Af k)) *ᵥ x) := by
  refine limit_iff.2 fun ε hε => ?_
  obtain ⟨L, t, c, G, r, s, e⟩ := h ε hε
  have r : Reg X c.gen G := ⟨L, t, r⟩
  obtain ⟨L', t', d, e1, e2⟩ := h₀.pull ⟨L, t, c, rfl, rfl⟩ A
  refine ⟨fun x => TowerAvatar.ex X G (A.map (algebraMap k (Af k)) *ᵥ x), (isSecondKindIntegral_zero_iff_regular.1 (((isSecondKindIntegral_zero_iff_regular.2 r).pull A h₀).subset e1.ge)).alg t'
    (fun x hx => e2.le ⟨hx.1, s hx.2⟩) fun x hx => ?_, fun x hx => e _ hx.2⟩
  exact ((tendsto_mulVec_fl A x).eventually (r.ev t (s hx.2))).mono fun y h => by rw [mat_emb]; exact h.2

variable (X κ V U G F u) in
structure IsSecondKindAvatar : Prop where
  ch : Ch X V U
  reg : IsSecondKindIntegral X V G u
  lim : X.IsLimit U F
  eq : ∀ y, X.co y ∈ U → F (X.co y) = X.ι (G (emb X.Φ y) - u (emb X.Φ y)) + κ * X.ι (u (emb X.Φ y))

theorem Ch.on (h : Ch X V U) (r : Reg X V G) : IsSecondKindAvatar X V U G 0 (X.padicAvatar₂ G) 0 := by
  obtain ⟨L, t, c, rfl, rfl⟩ := id h
  obtain ⟨L', t', r'⟩ := id r
  exact ⟨h, isSecondKindIntegral_zero_iff_regular.2 r, isLimit_tube_avatar t c (r'.mem_natAlg t'), fun y hy => by simp [avatar_co_eq_of_isReg t c t' r' ((co_mem_tube t c y).1 hy)]⟩

theorem IsSecondKindAvatar.pull (h : IsSecondKindAvatar X V U G u F κ) (h₀ : Ch X V₀ U₀) (A : Matrix n n' k) :
    IsSecondKindAvatar X (V₀ ∩ (mat X A *ᵥ ·) ⁻¹' V) (U₀ ∩ (A.map (algebraMap k (Af k)) *ᵥ ·) ⁻¹' U) (fun z => G (mat X A *ᵥ z))
      (fun z => u (mat X A *ᵥ z)) (fun x => F (A.map (algebraMap k (Af k)) *ᵥ x)) κ :=
  ⟨h₀.pull h.ch A, h.reg.pull A h₀, limit_pull h₀ h.lim A, fun y hy => by
    rw [co_mat, mat_emb]; exact h.eq _ (by rw [← co_mat]; exact hy.2)⟩

end ArtinSoluble.Z.K.ResidueDiscCover.PolarPartNumerator
