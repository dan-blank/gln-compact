import GaussianModel.RankTwo.GenericSurface.GenericLimit.IndependentPointsSpan

noncomputable section
namespace RankTwoForms.Limit
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology Finset Entropy
open scoped BigOperators
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α : Type} [Fintype α] {ε : ℝ} (Y : Coordinate W) (p : α → Equiv.Perm Site) (m : α → Member)

theorem tendsto_successive {n} (i : Fin n) : Tendsto (· i) (successive n) atTop := fun s h => by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    change ∀ᶠ ζ in successive n, ∀ᶠ z in atTop, Fin.snoc (α := fun _ => ℕ) ζ z i ∈ s
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last, eventually_const] using! h
    | cast i => simpa only [Fin.snoc_castSucc, eventually_const] using! ih i

theorem tendsto_ex_fixed (g) (m : Member) (e : Cls := 0) : Tendsto (fun l => Y.ex (m.problem (.ofPoint g l.1 l.2 e))) farLegs (𝓝 (Y.least (some ⟨g, e⟩, m))) :=
  fun _ h => (mem_bind'.1 (Y.tendsto_ex_letter 1 (some ⟨g, e⟩, m) h) |> Eventually.mono (f := farLegs) <| fun _ h => (Eventually.exists (f := atTop) h).choose_spec)

abbrev test (K : L.Sub (Σ _ : α, Unit)) (P : Problem) : ℝ := rk (blockOf (Y.member P) p m ⊓ K)

theorem far_le (e : 0 < ε) : ∃ ξ > 0, ∀ B, ∀ᶠ l in farLegs, ∀ K, ∀ᶠ ζ in atTop, ∀ A {u}, Good Y m ξ A l.1 l.2 u →
    test Y p m K (onLine B l ζ) ≤ test Y p m K (.on u A l.1 l.2 0) + ε := by
  have d : 0 < ε / 3 := by positivity
  obtain ⟨n, ω, t, i, ξ, o, h⟩ := exists_spanning Y p m d
  refine ⟨ξ, o, fun B => ?_⟩
  filter_upwards [eventually_genericRows.1 ((eventually_good Y m (fun _ : Fin n => B) o).and ((i.tendsto (fun _ => B) (table m)).eventually_le_const (lt_add_of_pos_right _ o))),
    eventually_all.2 fun a => farLegs_ordered (m a)] with l late ord K
  obtain ⟨v, lim⟩ := Y.hasLimits.line p B K ord
  obtain ⟨z, ⟨b, c⟩, lo⟩ := (late.and (eventually_all.2 fun j => (tendsto_successive j).eventually (lim.eventually_const_le (sub_lt_self _ d)))).exists
  filter_upwards [lim.eventually_le_const (lt_add_of_pos_right _ d)] with ζ hi A u g
  obtain ⟨j, le⟩ := h ⟨fun i => B * upper (z i : Adele), l.1, l.2⟩ A 0 u b c g K
  have : v - ε / 3 ≤ test Y p m K (.on u A l.1 l.2 0) + ε / 3 := (lo j).trans le
  exact hi.trans (by generalize test Y p m K (.on u A l.1 l.2 0) = x at this; linarith only [this])

end RankTwoForms.Limit
