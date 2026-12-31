import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Jets.NearbyPlaces

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion Topology
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {h n : ℕ} {x : Ix h → Y.Q} {l : Y.Q → ℂ_[p]} {z : ℂ_[p]} {ψ : CharacterSpace₂ p (⊤ : Subgroup Y.Q)}
variable (l n z ψ) in
def isIdentityComponentPoint : Prop := ‖z‖ ≤ p ^ n ∧ ∀ u, ‖l u‖ * p ^ (n + 2) ≤ 1 → ψ.1 u = exp (z * l u)
theorem isValueSeriesSum_value_mul_series (a : Y.Q) {f : ℂ_[p]⟦X⟧} (b : MpB (p ^ n) f) : isValueSeriesSum n l fun z (ψ : CharacterSpace₂ p ⊤) => ψ.1 a * sv f z := ⟨Unit, inferInstance, fun _ => ⟨a, trivial⟩, fun _ => f, fun _ => b, fun _ _ _ => by simp⟩
theorem isValueSeriesSum_const (c : ℂ_[p]) : isValueSeriesSum n l fun _ (_ : CharacterSpace₂ p ⊤) => c := by simpa only [mp_C, fun ψ : CharacterSpace₂ p (⊤ : Subgroup Y.Q) => ψ.2.1.2.2.1, one_mul] using isValueSeriesSum_value_mul_series (l := l) 1 (overconvergent_C (ρ := p ^ n) c)
variable (l n) in
def levelFunctionRing₂ : Subring (ℂ_[p] → CharacterSpace₂ p (⊤ : Subgroup Y.Q) → ℂ_[p]) where
  carrier := {F | isValueSeriesSum n l F}
  zero_mem' := isValueSeriesSum_const 0
  one_mem' := isValueSeriesSum_const 1
  neg_mem' := fun ⟨I, _, a, f, b, e⟩ => ⟨I, inferInstance, a, -f, fun k => boundedBeyondRadius_neg (b k), fun z ψ o => by simp [e z ψ o, mp_neg]⟩
  add_mem' := fun ⟨_, _, a, f, b, e⟩ ⟨_, _, a', f', b', e'⟩ => ⟨_, inferInstance, Sum.elim a a', Sum.elim f f', Sum.rec b b', fun z ψ o => by simp [e z ψ o, e' z ψ o]⟩
  mul_mem' := fun ⟨I, _, a, f, b, e⟩ ⟨I', _, a', f', b', e'⟩ => ⟨I × I', inferInstance, fun k => a k.1 * a' k.2, fun k => f k.1 * f' k.2, fun k => boundedBeyondRadius_mul (by positivity) (b _) (b' _), fun z ψ o => by
    simp only [Pi.mul_apply, e z ψ o, e' z ψ o, Finset.sum_mul_sum, Fintype.sum_prod_type, seriesValue_mul₂ o.1 (b _) (b' _), Subgroup.coe_mul, (cocycle_continuous_and_map_mul ψ.2.1).2.2.2.2.1, mul_mul_mul_comm]⟩
variable (l) in
abbrev identityComponentPoints₂ : Type := {q : ℂ_[p] × CharacterSpace₂ p (⊤ : Subgroup Y.Q) // ∃ n, isIdentityComponentPoint n l q.1 q.2}
variable (l) in
def identityComponentFunctions₂ : Subring (identityComponentPoints₂ l → ℂ_[p]) where
  carrier := {F | ∀ n, ∃ F' ∈ levelFunctionRing₂ n l, ∀ q : identityComponentPoints₂ l, isIdentityComponentPoint n l q.1.1 q.1.2 → F q = F' q.1.1 q.1.2}
  zero_mem' _ := ⟨0, zero_mem _, fun _ _ => rfl⟩
  one_mem' _ := ⟨1, one_mem _, fun _ _ => rfl⟩
  neg_mem' a n := let ⟨_, m, e⟩ := a n; ⟨_, neg_mem m, fun q o => congrArg Neg.neg (e q o)⟩
  add_mem' a b n := let ⟨_, m, e⟩ := a n; let ⟨_, m', e'⟩ := b n; ⟨_, add_mem m m', fun q o => congrArg₂ (· + ·) (e q o) (e' q o)⟩
  mul_mem' a b n := let ⟨_, m, e⟩ := a n; let ⟨_, m', e'⟩ := b n; ⟨_, mul_mem m m', fun q o => congrArg₂ (· * ·) (e q o) (e' q o)⟩
variable (hl : IsBoundedHom ⊤ l) {F : identityComponentPoints₂ l → ℂ_[p]}
include hl
variable (S : NodalCurveWithGroup p Y.Q Y.g) (fr : Y.IsSurfaceSystemOf ⊤ x) (i : Ix h)
include S fr i
end ProPGrothendieck.HyperbolicCurves
