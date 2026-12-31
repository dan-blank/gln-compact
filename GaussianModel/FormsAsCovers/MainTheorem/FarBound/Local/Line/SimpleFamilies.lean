import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.FrameArrows
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.PencilLifts
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.PolarisationRounding

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology Robustness.Ranks
open GaussianFoundations.Laurent (OpField)
open Grand.Limit (Divisors)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Lift (Frac numbers)
open Lift.Worlds (ruleOf)
open Words (Lat)
open scoped Grand.GradedComplexes

variable {P P' ι V K Φ N κ B G : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n L : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {k : f.lines.Fits H H'} [Fintype V] [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  {Λ : Degrees K Φ} {deg : V → Deg H} {𝒱 : FormsAsCovers.Bound.Flat.Values} [AddCommGroup N] [Module 𝒱.R N] {h : Deg H'} {T : ℕ+} {δ η C : ℝ} {A : Subring Φ} [Fintype κ]

local notation "𝐀" => X'.self.all.rich H'

theorem spaces_ops (W : Words.Pair N 𝒱) (ω : G → Module.End 𝒱.R N) : (fun g => onPairs W W (ω g)) = (W.ops ω).spaces.e := funext fun g => by
  by_cases m : ω g ∈ W.ring
  · exact ObjectProperty.hom_ext _ (Sends.hom_eq ⟨m.1, m.2⟩ (ModuleCat.ofHom (W.act (ω g))) fun v => (Words.Pair.act_cls m v).symm)
  exact (dite_eq_right fun k => m ⟨k.1, k.2⟩).trans ((congrArg Lift.Worlds.spaceMap (show W.act (ω g) = 0 from dite_eq_right m)).trans Lift.Worlds.spaceMap_zero).symm

theorem kills_pair {M : Lat Λ} (t : Λ.IsTame A) {x : Submonoid.center Φ} (k : M.hi ≤ M.lo.comap (M.φ x)) : (M.pair t).hi ≤ (M.pair t).lo.comap (M.φ x) :=
  closure_le_comap (QuaternionForms.Gauge.eq_zero _ (Submodule.map_le_iff_le_comap.2 (times_le.2 fun a m v i => Submodule.mem_comap.2 <|
    Set.mem_of_eq_of_mem congr($((Commute.map (Submonoid.mem_center_iff.1 x.2 a) M.φ).eq.symm) v) (mem_times m (k i)))))

variable {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (ρ : Ray n deg (k.mid h) F) {𝒰 : Set (Lift.Chart (X'.self.all.rich H'))}
  {ξ : Frac (X'.self.all.rich H') → Submonoid.center Φ}

variable (n f h F 𝒰 ξ) in
structure AreLocal : Prop where
  small : ∀ c ∈ 𝒰, Dom 𝐀 ((n : ℝ)⁻¹ • h) c.u.g
  mem {q : Frac 𝐀} : q.1 ∈ 𝒰 → ∃ c, (ξ q).1 ∈ Λ.sec c
  ratio {q : Frac 𝐀} : q.1 ∈ 𝒰 → ∀ v w t t', F.act v w (t * f.low H' (q.1.s q.2).x * t') = ξ q * F.act v w (t * f.low H' q.1.u.x * t')

variable (T) in
def Ray.weight (j : ℕ) : ℝ := f.lines.share T (j • h) * ‖F.act (ρ.row j) (ρ.row j) 1‖

namespace HasPencils
variable [Grand.Variety.Serves K Φ] (p : HasPencils ι d d' L n C) (far : (numbers d').N < L) (long : IsLong n k h T δ) {α : Type*} {l : Filter α} {M : α → Lat Λ} {𝓐 : Set (Subring Φ)}
  (deep : Lat.IsDeep l M 𝓐) (charts : AreLocal n f h F 𝒰 ξ) {parts : κ → Lift.Worlds.Part (X'.self.all.rich H')} (w : κ → B → ℤ) {a : ℕ → ℝ} {𝒩 : Set (Frac (X'.self.all.rich H'))}
  (sums : Sums L h 𝒰 parts a 𝒩) (nil : ∀ᶠ i in l, ∀ q ∈ 𝒩, q.1 ∈ 𝒰 ∧ ∃ j : ℕ, (M i).hi ≤ (M i).lo.comap ((M i).φ (ξ q ^ j)))
include p far long deep charts sums nil

theorem eventually_weighs (t : Λ.IsTame A) (mem : A ∈ 𝓐) (ψ : Φ →+* Φ) (le : F.ring ≤ A.comap ψ) (copy : ∀ x, ∃ γ : GaussianFoundations.Laurent.Sym, ψ x = γ • x) (pos : 0 < η) :
    ∀ᶠ i in l, letI m := (M i).base.space.len
    Weighs (pencilLiftConstant κ d' L a * (C * (δ / (T : ℕ) * m + η))) ((∑ j ∈ Ico 1 L, a j * ρ.weight T j) * m) (ρ.weight T 1 * m) parts w ((M i).ops t (ψ <| ρ.arrow T ξ ·)) := by
  obtain ⟨s, round⟩ := p ρ long
  have fix (x : Submonoid.center Φ) : ψ x = x := (copy x).elim fun γ e => e.trans (FormsAsCovers.Near.Lift.fixed_of_central x.2 γ)
  have norm x : ‖ψ x‖ = ‖x‖ := (copy x).elim fun γ e => by simp [e]
  filter_upwards [s.eventually_all.2 fun x _ => eventually_generic t deep mem (le x.2) pos, nil] with i all nil
  obtain ⟨Q, q⟩ := round (𝒰 := 𝒰) (ξ := ξ) (m := (M i).base.space.len) (η := η) (isWord_pair t (M i) ψ le) ENNReal.toReal_nonneg
    (fun x m => by simpa only [IsGeneric, norm, Words.Pair.len_eq] using! all x m) ⟨fun {q} m => by
      have := (M i).mem_ring t (.inr ⟨charts.mem m, fun a _ => (Submonoid.mem_center_iff.1 (ξ q).2 a).symm⟩)
      rw [RingHom.comp_apply, fix]; exact ⟨this.1, this.2⟩, charts.ratio⟩ charts.small
  simp only [sum_mul, mul_assoc (a _)]
  exact sums.weighs w (x := (ρ.weight T · * (M i).base.space.len)) far (sums.has q.inv fun x m => (nil x m).2.imp fun j k => q.nil (nil x m).1
    (by rw [RingHom.comp_apply, show ψ (ξ x ^ j) = _ from fix (ξ x ^ j)]; exact kills_pair t k)) (spaces_ops ((M i).pair t) (fun s => (M i).φ (ψ (ρ.arrow T ξ s))) ▸ q.carries.some) fun j m =>
      ⟨le_of_add_le_of_nonneg_left (q.reg j m) (kerLen_nonneg ..), by simpa only [Ray.weight, mul_assoc] using q.len j (Ico_subset_Icc_self m)⟩

end HasPencils

end FormsAsCovers.Summit.Far.Line
