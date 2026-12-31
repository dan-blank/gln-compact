import GaussianModel.FiniteCovers.MainTheoremPart01
import GaussianModel.QuaternionForms.LocalFactors.Statements.WeilExplicitFormula

noncomputable section

namespace QuaternionForms.Sig

section Maps
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Cone Translations
open GaussianFoundations (Flow)
variable {K : Type} [CField K] {α : Translations K Flow.line} {Z : Flow}

def weil (ι : WeilReal →ₜ* Z) (j : ∀ p : Nat.Primes, WeilGroup p × S3 →ₜ* Z) (f : Z → ENNReal) : ENNReal :=
  ∑' s : Option Nat.Primes, Option.elim s (∫⁻ x, f (ι x) ∂WeilReal.measure) fun p => ∫⁻ x, f (j p x) ∂WeilGroup.measure p

theorem lintegral_equiv {D W : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
    [Group W] [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] (w : D ≃ₜ* W) {μ : Measure D} {ν : Measure W}
    (e : μ.map w = ν) (g : D → ENNReal) : ∫⁻ σ, g σ ∂μ = ∫⁻ x, g (w.symm x) ∂ν := by
  have emb : MeasurableEmbedding w := w.toHomeomorph.measurableEmbedding
  simp only [← e, emb.lintegral_map, w.symm_apply_apply]

section One
variable {o : α.Place} {C : o.Completion} {M : C.S.Covering} {X : α.Extension Z}

theorem conj_localisation (l : Localisation X M) (e : X.L →ₒ M.L) (r : M.G → Z) (base : ∀ a, e (X.i a) = M.φ (C.ι a))
    (act : ∀ σ a, M.T σ (e a) = e (X.β (r σ) a)) : ∃ g : Z, ∀ σ, r σ = g * (l.r σ).1 * g⁻¹ := by
  obtain ⟨g, -, c⟩ := X.out.conjugate l.e e fun a => by rw [base, l.base]
  refine ⟨g, fun σ => ?_⟩
  have same (a) : X.β (r σ * g) a = X.β (g * (l.r σ).1) a := l.e.injective (by
    simpa only [c, l.equivariant, X.β.mul_apply] using (act σ a).symm)
  exact eq_mul_inv_of_mul_eq (Translations.eq_of_apply X.β same)

theorem lintegral_localisation (l : Localisation X M) (Δ : Disc M.T.hat) (s : Spot) {f : Z → ENNReal} (m : Measurable f)
    (one : f 1 = 0) : ∫⁻ z, f z ∂(l.B.measure s) = ∫⁻ σ, f (l.r σ).1 ∂(ENNReal.ofReal s.vol • Δ.crossing) := by
  have m' : Measurable fun x : l.o.D => f x.1 := m.comp measurable_subtype_coe
  have sub : Function.support (fun x : l.o.D => f x.1) ⊆ {(1 : l.o.D)}ᶜ := by
    rintro x n rfl; exact n one
  have key : ∫⁻ z, f z ∂(l.B.disc.crossing.map (Subtype.val : l.o.D → Z)) = ∫⁻ σ, f (l.r σ).1 ∂Δ.crossing := by
    refine (lintegral_map m measurable_subtype_coe).trans ?_
    rw [l.crossing Δ]
    exact (setLIntegral_eq_of_support_subset sub).trans (lintegral_map m' (map_continuous l.r).measurable)
  rw [Place.Completion.measure, lintegral_smul_measure, lintegral_smul_measure]
  exact congrArg _ key

end One

end Maps

section Worlds
open GaussianFoundations Laurent Integers Set Function Filter Topology MeasureTheory Cone Translations
variable {K : Type} [CField K] {α : Translations K Flow.line} {Z Y : Flow} {Λ : Lin} [World Λ] [Large Λ] {Θ : Integers.Theta Λ}

theorem exists_extension {φ : OpsIn K Λ} (h : φ.PresentsCover Θ.cover α) (N : Integers.Cover Θ Z) :
    ∃ (X : α.Extension Z) (ψ : OpsIn X.L Λ), ψ.PresentsCover N X.β ∧ ∀ a, ψ (X.i a) = φ a := by
  obtain ⟨L, _, β, ψ, k⟩ := exists_presentsCover N
  obtain ⟨i, e⟩ : ∃ i : K →ₒ L, ∀ a, ψ (i a) = φ a := OpHom.exists_factor (C := Op Λ) ⟨φ.1, φ.2, φ.3⟩ ⟨ψ.1, ψ.2, ψ.3⟩
    fun a => k.mem_range.2 (N.le (h.mem_range.1 ⟨a, rfl⟩))
  have inj : Injective ψ := OpHom.injective (⟨ψ.1, ψ.2, ψ.3⟩ : L →ₒ Op Λ)
  have back {a} (m : Θ.field (ψ a).graph) : a ∈ range i := (h.mem_range.2 m).imp fun b f => inj ((e b).trans f)
  have const (a) : i a ∈ QuaternionForms.consts L ↔ a ∈ QuaternionForms.consts K := by rw [k.mem_consts, e, h.mem_consts]
  refine ⟨⟨L, β, i, Z.toLine.surjective, Z.isCompact_ker, ⟨fun m => ?_, fun ⟨a, m, e⟩ => e ▸ (const a).2 m⟩, fun σ a => inj (Op.graph_inj.1 ?_),
    fun {a} f => back (N.fixed (k.mem_range.1 ⟨a, rfl⟩) fun g z => by rw [← k.act, f g z])⟩, ψ, k, e⟩
  · obtain ⟨a, rfl⟩ := back (Θ.cover.act.constants_le (k.mem_consts.1 m)); exact ⟨a, (const a).1 m, rfl⟩
  rw [k.act, e, e, h.act]; exact N.apply_eq Θ.cover.toAbove rfl (h.mem_range.1 ⟨a, rfl⟩)

theorem exists_inclusion {N : Integers.Cover Θ Z} {M : Integers.Cover Θ Y} {q : GaussianFoundations.Motives.Onto Z Y}
    (r : GaussianFoundations.Motives.GaloisCurveConstruction.Restricts N M q) {X : α.Extension Z} {X' : α.Extension Y} {ψ : OpsIn X.L Λ} {ψ' : OpsIn X'.L Λ}
    (k : ψ.PresentsCover N X.β) (k' : ψ'.PresentsCover M X'.β) (same : ∀ a, ψ' (X'.i a) = ψ (X.i a)) :
    ∃ i : X'.L →ₒ X.L, (∀ a, i (X'.i a) = X.i a) ∧ ∀ z a, X.β z (i a) = i (X'.β (q z) a) := by
  obtain ⟨i, e⟩ : ∃ i : X'.L →ₒ X.L, ∀ a, ψ (i a) = ψ' a := OpHom.exists_factor (C := Op Λ) ⟨ψ'.1, ψ'.2, ψ'.3⟩ ⟨ψ.1, ψ.2, ψ.3⟩
    fun a => k.mem_range.2 (r.mem.1 (k'.mem_range.1 ⟨a, rfl⟩)).1
  have inj : Injective ψ := OpHom.injective (⟨ψ.1, ψ.2, ψ.3⟩ : X.L →ₒ Op Λ)
  refine ⟨i, fun a => inj ((e _).trans (same a)), fun z a => inj (Op.graph_inj.1 ?_)⟩
  rw [k.act, e, e, k'.act]; exact (r.act (k'.mem_range.1 ⟨a, rfl⟩) z).symm

end Worlds
end QuaternionForms.Sig
