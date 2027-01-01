import ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicCharacters
import ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.Characters
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.TrivialCharacter
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.LimitFields.Sequences
import ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Characters
noncomputable section
namespace ArtinSoluble.L.Fam
open Filter Ultra Topology
open Z (Form IsFieldSeq IsSetSeq)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L L₁ : LimitField p} [B.Over L.toSubgroup] {χ ψ ν : Ch L}
  {χ' ψ' : ℕ → GQ → ℂ_[p]} {k l : GQ → ℤ} {G : ℕ → Subgroup GQ} {S S₀ : Set (Place p)} {S' : ℕ → Set QPlace} {π π₁ : ℕ → Form} {C : Coef p}
  {t : Bool}

open LimitFieldTwists
open ArtinSoluble.C.Zeta.LimitFieldCharacters (exists_fields ae_open)

theorem LimitFieldTwists.fin_comp {X Y : Type} [Monoid X] [Monoid Y] [TopologicalSpace X] [TopologicalSpace Y] {χ : X →ₜ* ℂ_[p]ˣ} (f : IsOfFinOrder χ)
    (j : Y →ₜ* X) : IsOfFinOrder (χ.comp j) := (MonoidHom.mk' (fun χ : X →ₜ* ℂ_[p]ˣ => χ.comp j) fun _ _ => rfl).isOfFinOrder f

theorem LimitFieldTwists.conj_res {H H₁ : Subgroup GQ} {α} (le : H ≤ B.E) (h : HasWt B H α k) (a : GQ) (m : ∀ g ∈ H₁, a * g * a⁻¹ ∈ H)
    (o : IsOpen (H₁ : Set GQ)) : HasWt B H₁ (fun g => α (a * g * a⁻¹)) fun g => k (g * a⁻¹) :=
  (h.conj (G₁ := H.comap (MulAut.conj a).toMonoidHom) le a fun _ => .rfl).res
    (fun g m => by simpa [mul_assoc] using (Subgroup.normal_of_index_eq_two B.index).conj_mem _ (le m) a⁻¹) m o

theorem IsLift.eqOn (h : IsLift B χ χ' k) (hG : IsFieldSeq L.toSubgroup G)
    (lim : ∀ s (h : ofSeq p s ∈ L.toSubgroup), Tendsto (fun m => ψ' m (s m)) NatHyperfilter (𝓝 (χ ⟨_, h⟩))) {n : ℕ} (n0 : 0 < n)
    (pw : ∀ᶠ m in NatHyperfilter, ∀ x : L.toSubgroup, toAbsoluteGalois p x ∈ G m → ψ' m (toAbsoluteGalois p x) ^ n = (χ x : ℂ_[p]) ^ n) :
    ∀ᶠ m in NatHyperfilter, Set.EqOn (χ' m) (ψ' m) (G m) := Z.los_eventually_forall fun s hs => by
  obtain ⟨a, a0, ha⟩ := h.pow
  have mem := (hG s).2 hs
  refine roots_eq _ (h.lim s mem) (lim s mem) (mul_pos a0 n0) ?_
  filter_upwards [ha G hG, pw, hs, near_mem mem] with m h1 h2 h3 ⟨x, e⟩
  rw [e] at h3 ⊢
  rw [pow_mul, pow_mul', h1 x h3, h2 x h3, pow_right_comm]

theorem IsLift.wt_mul (h : IsLift B χ χ' k) (y : L.toSubgroup) (g) : k (g * (toAbsoluteGalois p y)⁻¹) = k g := by
  obtain ⟨G, hG⟩ : ∃ G, IsFieldSeq L.toSubgroup G := let ⟨_, _, h⟩ := exists_fields L; ⟨_, h⟩
  obtain ⟨n, n0, pw⟩ := h.pow
  have up : ∀ᶠ m in NatHyperfilter, ∀ g ∈ G m, ∃ x : L.toSubgroup, g = toAbsoluteGalois p x := Z.los_eventually_forall fun s m => near_mem ((hG s).2 m)
  obtain ⟨m, up, ⟨le, -⟩, o, w, pw⟩ := (up.and ((ae_le B hG).and ((ae_open hG).and ((h.alg G hG).and (pw G hG))))).exists
  replace w := w.zpow le n
  have o' : IsOpen ((G m ⊓ (G m).comap (MulAut.conj (toAbsoluteGalois p y)).toMonoidHom : Subgroup GQ) : Set GQ) :=
    o.inter (o.preimage (IsTopologicalGroup.continuous_conj _))
  have := (conj_res le w (toAbsoluteGalois p y) (fun _ h => (Subgroup.mem_inf.1 h).2) o').unique (inf_le_left.trans le) ((w.res le inf_le_left o').congr fun g hg => by
    obtain ⟨x, rfl⟩ := up g hg.1
    have := pw (y * x * y⁻¹) (by simpa using hg.2)
    rw [map_mul χ, map_mul χ, map_inv χ, mul_inv_cancel_comm, ← pw x hg.1] at this
    simpa using this)
  simpa [n0.ne'] using congrFun this g

variable (B) in
theorem LimitFieldTwists.exists_app (f : IsOfFinOrder χ) : ∃ χ', App (fun x => (χ x).1) χ' ∧ IsLift B χ χ' 0 := by
  obtain ⟨χ', c, ap : App (fun x => (χ x).1) χ'⟩ := Z.exists_locallyConstant_seq (LimitFieldTwists.lc f)
  obtain ⟨n, n0, e⟩ := LimitFieldTwists.exists_pow f
  have pw : ∀ G, IsFieldSeq L.toSubgroup G → ∀ᶠ m in NatHyperfilter, ∀ g ∈ G m, χ' m g ^ n = 1 := fun G hG =>
    Z.los_eventually_forall fun s m => (ap s ((hG s).2 m)).mono fun _ h => by rw [h, e]
  refine ⟨χ', ap, fun s m => EventuallyEq.tendsto (ap s m), fun G hG => ?_, n, n0, fun G hG => (pw G hG).mono fun m h x k => by rw [h _ k, e]⟩
  filter_upwards [ae_le B hG, ae_open hG, pw G hG, ap.eq 1 1 (map_one _), App.mul (f := (Units.coeHom _).comp χ.toMonoidHom) ap hG] with m a o pw h1 h2
  exact (hasWt_zero_iff a.1 o).2 ⟨⟨(c m).continuous.continuousOn, by simpa using h1, h2, by simp⟩, n, n0, pw⟩

theorem LimitFieldTwists.unr_of_lim (st : IsStable L.toSubgroup S) (lim : ∀ s (h : ofSeq p s ∈ L.toSubgroup), Tendsto (fun m => χ' m (s m)) NatHyperfilter (𝓝 (χ ⟨_, h⟩)))
    (h : ∀ v s, Place.ofSeq p v ∉ S → ofSeq p s ∈ L.toSubgroup → (∀ m, s m ∈ (v m).I) → ∀ᶠ m in NatHyperfilter, χ' m (s m) = 1) : Z.UnrOut S χ := fun w n g hg => by
  obtain ⟨v, a, ha, (e : a • w = _)⟩ := Z.exists_ofSeq_mem_prime L w
  have : a * g * a⁻¹ ∈ (a • w).I := by simpa [Place.mem_I_smul, mul_assoc]
  rw [e, Place.I_ofSeq] at this
  by_contra ne
  refine limSub_subset (C := (Subtype.val '' {x | χ x ≠ 1})ᶜ) (L.isOpen.isOpenMap_subtype_val _ (isOpen_ne.preimage χ.continuous)).isClosed_compl ?_ this
    ⟨⟨a, ha⟩ * g * ⟨a, ha⟩⁻¹, by simpa, rfl⟩
  rintro s I ⟨⟨_, m⟩, k, ⟨⟩⟩
  exact k (Units.ext (tendsto_nhds_unique (lim s m) (EventuallyEq.tendsto (h v s (by rwa [← e, st.smul_mem_iff ha]) m I))))

theorem IsFix.one : IsFix (1 : Ch L) := ⟨.one, ⟨0, fun _ _ _ => one_pow _⟩, _, isLevel_pPlaces _, fun _ _ _ _ => rfl⟩
theorem IsFix.mul (h : IsFix χ) (h' : IsFix ψ) : IsFix (χ * ψ) := by
  obtain ⟨f, ⟨a, ha⟩, S, hS, u⟩ := h
  obtain ⟨f', ⟨b, hb⟩, T, hT, u'⟩ := h'
  refine ⟨f.mul f', ⟨a + b, fun w g m => ?_⟩, _, hS.union hT.toIsPrimeSet, fun w n g m =>
    (congrArg₂ (· * ·) (u w (mt .inl n) g m) (u' w (mt .inr n) g m)).trans (one_mul 1)⟩
  change (χ g * ψ g) ^ _ = 1
  rw [mul_pow, pow_add, pow_mul, pow_mul', ha w g m, hb w g m]; simp
theorem IsFix.conj (h : IsFix χ) (a : 𝔾 p) (ha) : IsFix (Ch.conj (L₁ := L₁) χ a ha) := by
  obtain ⟨f, ⟨e, he⟩, S, hS, u⟩ := h
  have I : ∀ {w : Place p} {g}, g ∈ w.I → a * g * a⁻¹ ∈ (a • w).I := by simp [Place.mem_I_smul, mul_assoc]
  exact ⟨fin_comp f _, ⟨e, fun w g m => he _ _ (I m)⟩, Place.char ⁻¹' (Place.char '' S),
    ⟨⟨fun g _ w h => by simpa [Place.char_smul] using h, hS.finite.subset (Set.image_preimage_subset ..)⟩, fun w h => ⟨w, hS.pPlaces_subset h, rfl⟩⟩,
    fun w n g m => u (a • w) (fun h => n ⟨_, h, by simp [Place.char_smul]⟩) _ (I m)⟩
theorem IsFix.res (h : IsFix χ) (le : L₁ ≤ L) : IsFix (Ch.res χ le) := by
  convert h.conj (L₁ := L₁) 1 fun g m => by simpa using le m
  exact DFunLike.ext _ _ fun g => congrArg χ (Subtype.ext (show g.1 = 1 * g * 1⁻¹ by simp))
theorem IsLift.unique (h : IsLift B χ χ' k) (h' : IsLift B χ ψ' l) (hG : IsFieldSeq L.toSubgroup G) :
    k = l ∧ ∀ᶠ m in NatHyperfilter, Set.EqOn (χ' m) (ψ' m) (G m) := by
  obtain ⟨n, n0, pw⟩ := h'.pow
  have e := h.eqOn hG h'.lim n0 (pw G hG)
  obtain ⟨m, a, b, c, d⟩ := (e.and ((ae_le B hG).and ((h.alg G hG).and (h'.alg G hG)))).exists
  exact ⟨c.unique b.1 (d.congr a), e⟩
theorem IsLift.mul (h : IsLift B χ χ' k) (h' : IsLift B ψ ψ' l) : IsLift B (χ * ψ) (χ' * ψ') (k + l) := by
  obtain ⟨a, a0, ha⟩ := h.pow
  obtain ⟨b, b0, hb⟩ := h'.pow
  refine ⟨fun s m => (h.lim s m).mul (h'.lim s m), fun G hG => ?_, _, mul_pos a0 b0, fun G hG => ?_⟩
  · filter_upwards [ae_le B hG, h.alg G hG, h'.alg G hG] with m a b c using b.mul a.1 c
  filter_upwards [ha G hG, hb G hG] with m h1 h2 x hx
  change (χ' m _ * ψ' m _) ^ _ = ((χ x).1 * (ψ x).1) ^ _
  rw [mul_pow, pow_mul, pow_mul', h1 x hx, h2 x hx]; ring
theorem IsLift.zpow (h : IsLift B χ χ' k) (n : ℤ) : IsLift B (χ ^ n) (χ' ^ n) (n • k) := by
  have e : ∀ x, ((χ ^ n) x).1 = (χ x).1 ^ n := fun x => map_zpow ((Units.coeHom ℂ_[p]).comp (.mk' (fun χ : Ch L => χ x) fun _ _ => rfl)) χ n
  refine ⟨fun s m => e _ ▸ (h.lim s m).zpow₀ n (.inl (Units.ne_zero _)), fun G hG => ((ae_le B hG).and (h.alg G hG)).mono fun _ a => a.2.zpow a.1.1 n,
    h.pow.imp fun a ha => ⟨ha.1, fun G hG => (ha.2 G hG).mono fun m k x hx => ?_⟩⟩
  simp only [← zpow_natCast, Pi.pow_apply, e] at k ⊢
  rw [zpow_comm, k x hx, zpow_comm]
theorem IsLift.res (h : IsLift B χ χ' k) (le : L₁ ≤ L) : IsLift B (Ch.res χ le) χ' k := by
  obtain ⟨F, _, hF⟩ := exists_fields L
  refine ⟨fun s m => h.lim s (le m), fun G hG => ?_, h.pow.imp fun n a => ⟨a.1, fun G hG => ?_⟩⟩
  · filter_upwards [ae_le B hF, h.alg _ hF, hF.le hG le, ae_open hG] with m a b c d using b.res a.1 c d
  · filter_upwards [a.2 _ hF, hF.le hG le] with m a b x hx using a ⟨x, le x.2⟩ (b hx)
theorem IsLift.conj (h : IsLift B χ χ' k) (a : 𝔾 p) (ha) (a' : ℕ → GQ) (e : a⁻¹ * ofSeq p a' ∈ L₁) :
    IsLift B (Ch.conj (L₁ := L₁) χ a ha) (fun m g => χ' m (a' m * g * (a' m)⁻¹)) fun g => k (g * (toAbsoluteGalois p a)⁻¹) := by
  obtain ⟨F, _, hF⟩ := exists_fields L
  have le : ∀ G, IsFieldSeq L₁.toSubgroup G → ∀ᶠ m in NatHyperfilter, ∀ g ∈ G m, a' m * g * (a' m)⁻¹ ∈ (F m).fixingSubgroup := fun G hG =>
    Z.los_eventually_forall fun s m => (hF (a' * s * a'⁻¹)).1 (by simpa [mul_assoc] using ha _ (mul_mem (mul_mem e ((hG s).2 m)) (inv_mem e)))
  have val : ∀ y x : L₁.toSubgroup, ∃ z : L.toSubgroup, z.1 = a * (y * x * y⁻¹).1 * a⁻¹ ∧ χ z = Ch.conj χ a ha x := fun y x =>
    ⟨⟨_, ha _ (y * x * y⁻¹).2⟩, rfl, show Ch.conj χ a ha (y * x * y⁻¹) = _ by simp⟩
  refine ⟨fun s m => ?_, fun G hG => ?_, h.pow.imp fun n k => ⟨k.1, fun G hG => ?_⟩⟩
  · obtain ⟨⟨z, hz⟩, e1, e2⟩ := val ⟨_, e⟩ ⟨_, m⟩
    obtain rfl : z = ofSeq p (a' * s * a'⁻¹) := by simpa [mul_assoc] using e1
    exact e2 ▸ h.lim _ hz
  · filter_upwards [ae_le B hF, h.alg _ hF, le G hG, ae_open hG, near_coset e] with m h1 h2 h3 o ⟨y, hy⟩
    convert conj_res h1.1 h2 _ h3 o using 2 with g
    simpa [hy, mul_assoc] using (h.wt_mul ⟨_, ha _ y.2⟩ (g * (toAbsoluteGalois p a)⁻¹)).symm
  · filter_upwards [k.2 _ hF, le G hG, near_coset e] with m h1 h2 ⟨y, hy⟩ x hx
    obtain ⟨z, e1, e2⟩ := val y x
    have : a' m * toAbsoluteGalois p x * (a' m)⁻¹ = toAbsoluteGalois p z := by simp [hy, e1, mul_assoc]
    rw [this, ← e2]; exact h1 z (this ▸ h2 _ hx)
variable (B) in
theorem exists_isLift (f : IsOfFinOrder χ) : ∃ χ', IsLift B χ χ' 0 := (exists_app B f).imp fun _ h => h.2

theorem HasWt.isLift {H : Subgroup GQ} {α : GQ → ℂ_[p]} (h : HasWt B H α k) (hH : H ≤ B.E)
    (e : ∀ g : L.toSubgroup, toAbsoluteGalois p g ∈ H ∧ α (toAbsoluteGalois p g) = χ g) : IsLift B χ (fun _ => α) k := by
  have o : IsOpen (H : Set GQ) := by obtain ⟨α, rfl, -⟩ := h; exact α.K.fixingSubgroup_isOpen
  refine ⟨fun s m => ?_, fun G hG => ?_, 1, one_pos, fun _ _ => .of_forall fun _ x _ => by rw [(e x).2]⟩
  · rw [← (e _).2]
    exact (h.isChar.cont.continuousAt (o.mem_nhds (e ⟨_, m⟩).1)).tendsto.comp (by rw [toAbsGaloisRat_ofSeq]; exact tendsto_ultralimit s)
  · have : ∀ᶠ m in NatHyperfilter, G m ≤ H := Z.los_eventually_forall fun s m => (Z.toGQ_ofSeq_mem_iff_eventually ⟨H, o⟩ s).1 (e ⟨_, (hG s).2 m⟩).1
    filter_upwards [this, ae_open hG] with m using h.res hH

theorem IsCrit.mul (h : IsCrit B W t χ) (f : IsOfFinOrder ψ) : IsCrit B W t (χ * ψ) :=
  let ⟨_, _, a, c⟩ := h; let ⟨_, b⟩ := exists_isLift B f; ⟨_, _, a.mul b, by rwa [add_zero]⟩

variable (h : IsLim B W L π S₀ C)
include h

theorem IsLim.mono {C' : Coef p} (hS : IsLevel L.toSubgroup S) (k : S₀ ⊆ S) (le : C ≤ C') : IsLim B W L π S C' :=
  { h with level := hS, unr := fun v n => h.unr v (mt (k ·) n), rat := fun v n => (h.rat v (mt (k ·) n)).mono fun _ a i => Coef.Oc_le_Oc_of_le le (a i) }
end ArtinSoluble.L.Fam
