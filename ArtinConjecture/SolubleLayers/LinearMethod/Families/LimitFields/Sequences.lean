import ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
noncomputable section
namespace ArtinSoluble.L.Fam.LimitFieldTwists
open Filter Topology
open Z (IsFieldSeq IsSetSeq los los_eventually_forall los_eventually_imp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} {L : LimitField p} {G : ℕ → Subgroup GQ} {S : Set (Place p)} {S' : ℕ → Set QPlace}
  {s : ℕ → GQ} {v : ℕ → QPlace} {n : ℕ} {X Y : Type}

theorem finite_roots (n0 : 0 < n) : {z : ℂ_[p] | z ^ n = 1}.Finite :=
  (Polynomial.nthRootsFinset n (1 : ℂ_[p])).finite_toSet.subset fun _ h => (Polynomial.mem_nthRootsFinset n0 _).2 h

theorem near_one (n0 : 0 < n) : ∀ᶠ z : ℂ_[p] in 𝓝 1, z ^ n = 1 → z = 1 :=
  mem_of_superset (((finite_roots n0).diff (t := {1})).isClosed.compl_mem_nhds (by simp)) fun _ h e => by_contra fun k => h ⟨e, k⟩

theorem roots_eq {l : Filter X} {a b : X → ℂ_[p]} (c : ℂ_[p]ˣ) (ha : Tendsto a l (𝓝 c)) (hb : Tendsto b l (𝓝 c)) (n0 : 0 < n)
    (e : ∀ᶠ m in l, a m ^ n = b m ^ n) : ∀ᶠ m in l, a m = b m := by
  have := ha.div hb c.ne_zero
  rw [div_self c.ne_zero] at this
  filter_upwards [this.eventually (near_one n0), e, hb.eventually_ne c.ne_zero] with m h e k
  exact eq_of_div_eq_one (h (by simp [div_pow, e, k]))

theorem exists_pow [Monoid X] [TopologicalSpace X] {χ : X →ₜ* ℂ_[p]ˣ} (f : IsOfFinOrder χ) : ∃ n > 0, ∀ x, (χ x : ℂ_[p]) ^ n = 1 :=
  f.exists_pow_eq_one.imp fun n h => ⟨h.1, fun x => by simpa using congrArg (fun χ : X →ₜ* ℂ_[p]ˣ => (χ x).1) h.2⟩

theorem lc [Monoid X] [TopologicalSpace X] {χ : X →ₜ* ℂ_[p]ˣ} (f : IsOfFinOrder χ) : IsLocallyConstant fun x => (χ x : ℂ_[p]) :=
  let ⟨_, n0, e⟩ := exists_pow f
  (IsLocallyConstant.iff_eventually_eq _).2 fun x => roots_eq (χ x) ((Units.continuous_val.comp χ.continuous).tendsto x) tendsto_const_nhds n0 (by simp [e])

theorem near {P : 𝔾 p → Prop} (h : ∀ᶠ x in 𝓝 (ofSeq p s), P x) : ∀ᶠ m in NatHyperfilter, ∃ x, P x ∧ toAbsoluteGalois p x = s m := by
  have o : IsOpenMap (toAbsoluteGalois p) := (toAbsoluteGalois p).toMonoidHom.isOpenMap_of_sigmaCompact (fun g => ⟨ofAbsGaloisRat p g, by simp⟩) (toAbsoluteGalois p).continuous
  exact tendsto_ultralimit s (toAbsGaloisRat_ofSeq (p := p) s ▸ o.image_mem_nhds h)

theorem near_coset {a : 𝔾 p} (h : a⁻¹ * ofSeq p s ∈ L) : ∀ᶠ m in NatHyperfilter, ∃ x : L.toSubgroup, s m = toAbsoluteGalois p (a * x) :=
  (near (P := fun x => a⁻¹ * x ∈ L) ((L.isOpen.preimage (continuous_const.mul continuous_id)).mem_nhds h)).mono fun _ ⟨_, h, e⟩ => ⟨⟨_, h⟩, by simp [e]⟩

theorem near_mem (h : ofSeq p s ∈ L.toSubgroup) : ∀ᶠ m in NatHyperfilter, ∃ x : L.toSubgroup, s m = toAbsoluteGalois p x := by
  simpa only [one_mul] using near_coset (L := L) (a := 1) (s := s) (by simpa)

theorem tendsto_ofAbsGaloisRat {u : QPlace} (h : ∀ᶠ m in NatHyperfilter, s m ∈ u.D) : Tendsto (fun m => ofAbsGaloisRat p (s m)) NatHyperfilter (𝓝 (ofSeq p s)) := by
  have t := tendsto_ultralimit fun m => ofAbsGaloisRat p (s m)
  rwa [← Place.ofAbsGaloisRat_toGQ_of_mem_decomposition (v := u) (Z.ofSeq_mem_D (p := p) (v := fun _ => u) h), toAbsGaloisRat_ofSeq,
    tendsto_nhds_unique (tendsto_ultralimit s) ((((map_continuous (toAbsoluteGalois p)).tendsto _).comp t).congr (by simp)),
    Place.ofAbsGaloisRat_toGQ_of_mem_decomposition ((Place.ofQ p u).isClosed_D.mem_of_tendsto t (h.mono fun _ => Place.ofAbsGaloisRat_mem_D_ofQ.2))]

def App (f : L.toSubgroup → X) (f' : ℕ → GQ → X) : Prop := ∀ s (h : ofSeq p s ∈ L.toSubgroup), ∀ᶠ m in NatHyperfilter, f' m (s m) = f ⟨_, h⟩

theorem App.eq {f : L.toSubgroup → X} {f'} (a : App f f') (s) (x : L.toSubgroup) (e : ofSeq p s = x) : ∀ᶠ m in NatHyperfilter, f' m (s m) = f x := by
  obtain ⟨x, h⟩ := x; subst e; exact a s h

theorem App.mul [Monoid X] {f : L.toSubgroup →* X} {f'} (a : App f f') (hG : IsFieldSeq L.toSubgroup G) :
    ∀ᶠ m in NatHyperfilter, ∀ x ∈ G m, ∀ y ∈ G m, f' m (x * y) = f' m x * f' m y := los_eventually_forall fun x hx => los_eventually_forall fun y hy => by
  rw [← hG] at hx hy
  filter_upwards [a x hx, a y hy, a.eq (x * y) (⟨_, hx⟩ * ⟨_, hy⟩) (map_mul ..)] with m h1 h2 h3
  rwa [h1, h2, ← map_mul]

theorem ofSeq_dec₀ (s : ℕ → PadicAbsoluteGaloisGroup₂ p) : ofSeq p (fun m => toAbsoluteGalois p (B.dec₀ (s m))) = B.dec₀ (ulim s) := by
  refine tendsto_nhds_unique (tendsto_ofAbsGaloisRat (u := B.toZ.inducedPlace 1) (.of_forall fun m => (B.toZ.mem_D_inducedPlace 1).2 ⟨s m, ?_⟩))
    ((((map_continuous B.dec₀).tendsto _).comp (tendsto_ultralimit s)).congr fun m => ?_) <;> simp [B.dec₀_eq, Z.Base.dec_apply]

variable {a : 𝔾 p} {γ : ℕ → GQ}

theorem ofSeq_dec (a) (s : ℕ → PadicAbsoluteGaloisGroup₂ p) : ofSeq p (fun m => (γ m)⁻¹ * toAbsoluteGalois p (B.dec₀ (s m)) * γ m) =
    (a⁻¹ * ofSeq p γ)⁻¹ * B.dec a (ulim s) * (a⁻¹ * ofSeq p γ) := by
  change ofSeq p (γ⁻¹ * (fun m => toAbsoluteGalois p (B.dec₀ (s m))) * γ) = _ * (a⁻¹ * B.dec₀ _ * a) * _
  rw [map_mul, map_mul, map_inv, ofSeq_dec₀]; group

theorem App.dec [CommMonoid X] {f : L.toSubgroup →* X} {f'} (ap : App f f') (lc : IsLocallyConstant f) (B : Base p) (h : a⁻¹ * ofSeq p γ ∈ L.toSubgroup) :
    ∀ᶠ m in NatHyperfilter, ∀ s (x : L.toSubgroup), B.dec a s = x → f' m ((γ m)⁻¹ * toAbsoluteGalois p (B.dec₀ s) * γ m) = f x := los fun s => los_eventually_forall fun x e => by
  have : B.dec a (ulim s) = (ulim x).1 := tendsto_nhds_unique_of_eventuallyEq (((map_continuous (B.dec a)).tendsto _).comp (tendsto_ultralimit s))
    (tendsto_subtype_rng.1 (tendsto_ultralimit x)) e
  filter_upwards [ap.eq _ (⟨_, h⟩⁻¹ * ulim x * ⟨_, h⟩) ((ofSeq_dec (B := B) (γ := γ) a s).trans (by rw [this]; rfl)),
    (tendsto_ultralimit x).eventually (lc.eventually_eq _)] with m h1 h2
  rw [h1, h2, map_mul, mul_comm, ← map_mul, mul_inv_cancel_left]

variable (B) in
theorem ae_le [o : B.Over L.toSubgroup] (hG : IsFieldSeq L.toSubgroup G) : ∀ᶠ m in NatHyperfilter, G m ≤ B.E ∧ G m ≤ B.F₀.fixingSubgroup :=
  .and (los_eventually_forall fun s h => (Z.toGQ_ofSeq_mem_iff_eventually B.E s).1 (o.le_E ((hG s).2 h)))
    (los_eventually_forall fun s h => (Z.toGQ_ofSeq_mem_iff_eventually ⟨_, B.F₀.fixingSubgroup_isOpen⟩ s).1 (o.le_E₀ ((hG s).2 h)))

end ArtinSoluble.L.Fam.LimitFieldTwists
