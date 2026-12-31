import ArtinConjecture.SolubleLayers.Lagrangians.SecondIdentityFromFirst
import ArtinConjecture.SolubleLayers.ZetaCocycles.NormRelationAssembly
import ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Congruences
noncomputable section
namespace ArtinSoluble.AnticyclotomicTorus
variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {D : R.Setting p} {ι : Type} {L L' : LimitField p} {S S' : Set (Place p)} {c : 𝔾 p}

def torLift {H : Type} [CommGroup H] [TopologicalSpace H] (f : L.toSubgroup →ₜ* H) (h : ∀ g, toTor L.toSubgroup c S g = 1 → f g = 1) :
    Tor L.toSubgroup c S →ₜ* H :=
  ⟨QuotientGroup.lift (torKer L.toSubgroup c S) f.toMonoidHom fun g hg => h g ((QuotientGroup.eq_one_iff g).2 hg), continuous_quot_lift _ f.continuous⟩
lemma kills (f : L.toSubgroup →ₜ* Multiplicative ℤ_[p]) (u : Z.UnrOut S f) (a : ∀ g h : L.toSubgroup, (h : 𝔾 p) = c * g * c⁻¹ → f h = (f g)⁻¹)
    (g) (h : toTor L.toSubgroup c S g = 1) : f g = 1 := toTor_eq_one.1 h (fun g => (f g).toAdd) ⟨f.continuous, f.map_mul, u, a⟩
lemma toTor_res (le : L' ≤ L) (s : S ⊆ S') (g) (h : toTor L'.toSubgroup c S' g = 1) : toTor L.toSubgroup c S (Z.incl le g) = 1 :=
  toTor_eq_one.2 fun a k => toTor_eq_one.1 h (fun g => a (Z.incl le g))
    ⟨k.1.comp (Z.incl le).continuous, fun _ _ => by rw [map_mul, k.2], fun w hw _ hg => k.3 w (mt (@s w) hw) _ hg, fun _ _ e => k.4 _ _ e⟩
def cj (c : 𝔾 p) (h : ∀ g ∈ L, c * g * c⁻¹ ∈ L) : L.toSubgroup →ₜ* L.toSubgroup :=
  ⟨.mk' (fun g => ⟨c * g * c⁻¹, h g g.2⟩) fun _ _ => Subtype.ext conj_mul.symm, Continuous.subtype_mk (by fun_prop) _⟩
@[simp] lemma coe_conj_eq (h) (g : L.toSubgroup) : (cj c h g : 𝔾 p) = c * g * c⁻¹ := rfl
lemma conj_eq {Γ H : Type} [Group Γ] [TopologicalSpace Γ] {K : Subgroup Γ} [CommGroup H] [TopologicalSpace H] (f : K →ₜ* H) {g h : K} {x : Γ}
    (hx : x ∈ K) (e : (h : Γ) = x * g * x⁻¹) : f h = f g := by
  lift x to K using hx
  rw [show h = x * g * x⁻¹ from Subtype.ext e]; simp
variable (B D ι) in
structure Input where
  two : ∀ v : QPlace, v.char = 2 → v.D ≤ B.E.toSubgroup
  (L L' : LimitField p)
  real : G.RealExt D L L'
  fld : G.IsFld D L
  fld' : G.IsFld D L'
  k : ℕ
  one_le : 1 ≤ k
  mu : ∀ g ∈ L', (p : ℤ_[p]) ^ k ∣ eps p g - 1
  (S₀ S : Set (Place p))
  sub : S₀ ⊆ S
  hp : pPlaces p ⊆ S₀
  level : IsLevel L S
  hR : D.R ⊆ S
  split : ∀ w ∈ S, D.c • w ∈ S ∧ ¬ G.Inert D L' w
  dec : ∀ w ∈ S, w ∉ pPlaces p → ∃ g : L'.toSubgroup, ↑g ∈ w.D ∧ toTor L.toSubgroup D.c S₀ (Z.incl real.le g) ≠ 1
  Q : ι → Marked p
  deep : ∀ i, (Q i).IsDeep L'
  probe : ∀ i, ∃ q : D.Probe, ∃ g ∈ L', (g • Q i).w = q.w ∧ (g • Q i).φ = q.φ ^ G.deg D.K L' q.w
  inert : ∀ i, G.Inert D L' (Q i).w
  inj : ∀ i j, (Q j).w ∈ (Q i).w.prime L' → i = j
  perm : ∀ g ∈ L, ∀ i, ∃ j, ∃ x ∈ L', x • g • Q i = Q j
  free : System.IsFree L' (S ∪ ⋃ i, (Q i).w.prime L') Q

namespace Input
variable [Fintype ι] (Y : Input B D ι) {X : R.Slice D} (I : Z.Imports B X)
abbrev U := Y.S ∪ ⋃ i, (Y.Q i).w.prime Y.L'
abbrev Γ : Type := Tor Y.L'.toSubgroup D.c Y.U
instance : IsFiniteZpModule p Y.Γ := Tor.zpFinite _ ((Y.level.mono Y.real.le).1.union (System.isPrimeSet_iUnion _))
lemma reached : Z.Reached D Y.L' := Z.reached_of_G Y.fld'.reached
lemma cc : D.c * D.c ∈ Y.L' := Y.fld'.reached.N_le D.c_sq
def τ (i : ι) : Y.L'.toSubgroup := ⟨(Y.Q i).τ, (Y.deep i).isTau.1.2⟩
lemma stable : IsStable Y.L Y.U := fun g hg w hw => hw.imp (Y.level.stable g hg w) fun h => by
  obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.1 h
  obtain ⟨j, x, hx, e⟩ := Y.perm (g * y) (mul_mem hg (Y.real.le hy)) i
  exact Set.mem_iUnion.2 ⟨j, G.Fld.sy ⟨x, hx, by rw [← e, mul_smul]; rfl⟩⟩
lemma c_mem {w} (h : D.c • w ∈ Y.U) : w ∈ Y.U := by
  rw [← Y.stable.smul_mem_iff (Y.real.le Y.cc), mul_smul]
  exact h.imp (fun h => (Y.split _ h).1) fun h => Set.mem_iUnion.2 ((Set.mem_iUnion.1 h).imp fun i h => G.Fld.tr ((G.Fld.nm_c_of_isFld Y.fld').prime h) (Y.inert i))

lemma c_τ (f : Y.L'.toSubgroup →ₜ* Multiplicative ℤ_[p]) (i) : f (cj D.c Y.fld'.conj_mem (Y.τ i)) = (f (Y.τ i))⁻¹ := by
  obtain ⟨q, g, hg, e, -⟩ := Y.probe i
  obtain ⟨n, hn, hD⟩ := q.c_fixes
  rw [← e, Marked.smul_w, Place.mem_D_smul] at hD
  have d := Y.deep i
  have e1 : eps p (Y.Q i).τ = 1 := mem_epsKer.1 (d.deep.2 ⟨Place.I_le_D _ d.isTau.1.1, d.isTau.1.2⟩)
  have z := d.moving.tame_injOn (Subgroup.mul_mem _ d.isTau.1.1 (Place.conj_mem_I hD d.isTau.1.1)) (Subgroup.one_mem _) (by
    rw [Place.tame_mul, Place.tame_conj _ _ e1, show (Y.Q i).w.tame 1 = 0 by simpa using (Y.Q i).w.tame_mul 1 1]; simp [e1, D.eps_N hn])
  rw [← map_inv]
  exact (conj_eq f (Y.L'.toSubgroup.mul_mem (inv_mem hg) (Y.fld'.conj_mem _ (mul_mem (Y.fld'.reached.N_le hn) hg)))
    ((inv_eq_of_mul_eq_one_right z).trans (by simp [τ, mul_assoc]))).symm

lemma free_τ : IsFreeFamily p fun i => toTor Y.L'.toSubgroup D.c Y.U (Y.τ i) := fun i => by
  obtain ⟨π, h1, h2⟩ := Y.free (.inl i)
  obtain ⟨u, hu⟩ := (PadicInt.isUnit_iff.2 ((PadicInt.norm_natCast_eq_one_iff (p := p)).2 D.p_odd.coprime_two_right)).exists_left_inv
  obtain ⟨m, hm⟩ := IsFiniteZpModule.exists_zpow (p := p) (Multiplicative.ofAdd u)
  obtain ⟨f, fu, ft⟩ : ∃ f : Y.L'.toSubgroup →ₜ* Multiplicative ℤ_[p], Z.UnrOut Y.U f ∧ ∀ j, f (Y.τ j) = m (π (cl _ _ (Y.Q j).τ)) :=
    ⟨m.comp (π.comp (toCl _ _)), fun w hw g hg => by simp [toCl_inertia hw hg], fun j => congrArg (m ∘ π) (cl_coe _).symm⟩
  obtain ⟨a, ha⟩ : ∃ a : Y.L'.toSubgroup →ₜ* Multiplicative ℤ_[p], ∀ g, a g = f g * (f (cj D.c Y.fld'.conj_mem g))⁻¹ :=
    ⟨f * (f.comp (cj D.c Y.fld'.conj_mem))⁻¹, fun _ => rfl⟩
  refine ⟨torLift a (kills a (fun w hw g hg => ?_) fun g h e => ?_), (ha _).trans ?_, fun j hj => (ha _).trans ?_⟩
  · rw [ha, fu w hw g hg, fu _ (mt Y.c_mem hw) _ (by simpa), mul_inv_cancel]
  · rw [ha, ha, conj_eq f (h := cj _ _ h) (g := g) Y.cc (by simp [e, mul_assoc]), show cj _ _ g = h from Subtype.ext e.symm]; simp
  · rw [c_τ, inv_inv, ft, show π (cl _ _ (Y.Q i).τ) = _ from h1, hm, ← hu, Nat.cast_two, mul_two]; rfl
  · rw [c_τ, ft, show π (cl _ _ (Y.Q j).τ) = _ from h2 (.inl j) (by simpa)]; simp

abbrev set : T.Setting B ι Y.Γ where
  seven_le := D.seven_le
  two_split := Y.two
  m := Y.k
  one_le := Y.one_le
  K := Y.L'
  le_E := (I.fam _ Y.reached).le_E
  mu := Y.mu
  c := D.c
  conj_mem := Y.fld'.conj_mem
  sq := Y.cc
  not_mem := (I.polarised _ Y.reached Y.fld'.conj_mem Y.cc).not_mem
  eps_c := by simp
  r₂ := (I.eight_dvd.trans (Subgroup.index_dvd_of_le (H := Y.L'.toSubgroup) Y.reached.le)).trans (dvd_of_eq (Nat.card_congr
    (Equiv.subtypeUnivEquiv fun (σ : 𝔾 p ⧸ Y.L'.toSubgroup) h => D.Kc_totallyComplex σ.out⁻¹ (by simpa using D.mem_Kc.2 (.inr (Y.reached.le h))))).symm)
  half := Z.eta D false Y.reached.le
  half_sq := (Z.eta_central _ _).sq
  half_one g := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; simp [Z.eta_val, D.sqrtEps_spec.2.1]
  S := Y.S
  level := Y.level.mono Y.real.le
  split := Y.split
  q := Y.Q
  deep := Y.deep
  inert := Y.inert
  distinct i j h := (Y.inj j i h).symm
  zpFinite := inferInstance
  torsionFree := inferInstance
  γ := toTor _ _ _
  surj := toTor_surjective
  anti _ _ := toTor_conj
  unr _ hw _ := toTor_inertia hw
  free := Y.free_τ

lemma notMem (i) : (Y.Q i).w ∉ Y.S := fun h => (Y.split _ h).2 (Y.inert i)
def twist : (Y.set I).Tor ∅ →ₜ* Tor Y.L.toSubgroup D.c Y.S₀ :=
  let f : Y.Γ →ₜ* _ := torLift ((toTor Y.L.toSubgroup D.c Y.S₀).comp (Z.incl Y.real.le)) (toTor_res _ (Y.sub.trans Set.subset_union_left))
  ⟨QuotientGroup.lift _ _ ((Y.set I).ker_le f fun i _ => toTor_inertia (g := Z.incl Y.real.le (Y.τ i)) (w := (Y.Q i).w) (S := Y.S₀)
    (fun h => Y.notMem i (Y.sub h)) (Y.deep i).isTau.1.1),
    continuous_quot_lift _ f.continuous⟩
end Input
end ArtinSoluble.AnticyclotomicTorus
