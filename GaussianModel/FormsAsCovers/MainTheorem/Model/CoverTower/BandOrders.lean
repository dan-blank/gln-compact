import GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.CompatibleEquations
import GaussianModel.FormsAsCovers.MainTheorem.Model.FinerCover.Main

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Close Filter NumberField
open FormsAsCovers.Period.Over (extra)
open FormsAsCovers.Cover.Hartogs (Follows follows_self follows_smaller)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {X : Total.Surface L n}

variable (X) in
def Total.Surface.RespectsUnitAgreement (y : ℕ → ℝ) : Prop := ∀ χ χ', (∀ H ∈ X.F.sqSizes, H.matrixSizes.Agree Variety.late (X.unit χ) (X.unit χ')) → extra y χ = extra y χ'

theorem _root_.FormsAsCovers.Cover.Hartogs.Follows.eventually_admissible_of_follows {P : Type} {l : Filter P} [CountableInterFilter l] {x} (r : Follows 𝓗 X l x) : ∀ᶠ p in l, X.RespectsUnitAgreement (x p).2 := by
  refine (FormsAsCovers.Cover.Link.eventually_nonneg (l := l) (A := {v | ∃ χ χ', (∀ H ∈ X.F.sqSizes, H.matrixSizes.Agree Variety.late (X.unit χ) (X.unit χ')) ∧ χ + -χ' = v})
    (Set.countable_range (Finsupp.basisSingleOne (ι := ℕ) (R := ℝ))) (fun v _ => (Finsupp.basisSingleOne (ι := ℕ) (R := ℝ)).mem_span v)
    (fun p => Finsupp.linearCombination ℝ (x p).2) ?_).mono
      fun p h χ χ' e => le_antisymm (by simpa [extra] using h _ ⟨χ', χ, fun H m => (e H m).symm, rfl⟩) (by simpa [extra] using h _ ⟨χ, χ', e, rfl⟩)
  rintro _ ⟨χ, χ', e, rfl⟩
  refine (r.shares (φ := 0) (χ := χ + -χ') ⟨1, 1, 𝓗.isUnits.agrees_one, fun H m => ?_, fun _ _ σ τ _ _ => ?_⟩).mono fun _ h => (h.trans (map_zero _)).ge
  · exact ((X.isUnits.agrees_one H m).trans (add_neg_cancel χ' ▸ X.isUnits.add m χ' (-χ'))).trans
      (((e H m).symm.mul (by simpa using X.isUnits.agrees_rep (-χ') H m)).trans (X.isUnits.add m χ (-χ')).symm)
  · exact (Auto.graph_hom σ.toHom 1).symm.trans (.trans (by rw [map_one, map_one]) (Auto.graph_hom τ.toHom 1))

namespace LieCover
variable (C D : LieCover Λ) (Fr : Ideles.DegOne (Fld n) → flow Λ) (S : Finset (Ideles.Place (Fld n)))

structure TotalSpaceBandData (T : Total 𝓖 𝓗 X) where
  L' : Lin
  [world : World L']
  [sheaves : GaussianFoundations.Sheaves L']
  [places : GaussianFoundations.Places L']
  R : Realisation C.cover L'
  rich : (Powers.Bands.consts R.curve).Rich
  bands : Summit.Cover.Bands (n := Graph.base n) R C.labels S (C.q ∘ Fr) fun p => (T.place p).1.det

attribute [instance] TotalSpaceBandData.world TotalSpaceBandData.sheaves TotalSpaceBandData.places

def Agree (τ : (flow C.labels → ℝ) →ₗ[ℝ] ℝ) (τ' : (flow D.labels → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ θ ∈ Summit.Cover.mild _, Continuous θ → ∀ θ', θ' ∘ D.q = θ ∘ C.q → τ' θ' = τ θ

def Obeys (T : Total 𝓖 𝓗 X) (τ : T.P → (flow C.labels → ℝ) →ₗ[ℝ] ℝ) (Q : BandEquationCondition L n) : Prop := ∃ (le : (CoverField.of C.cover).field ≤ X.F.field) (s : _), Q C.labels s ∧
  (∀ ψ, Profile ψ → ∀ ε > 0, ∃ x χ a b, (ψ, x) ∈ s ∧ (∀ H ∈ X.F.sqSizes, H.matrixSizes.Agree Variety.late (InvertibleMatrixClass.emb (FormsAsCovers.Cover.ClassField.sqMap le) <| x ·) (X.unit χ)) ∧
    Summit.Cover.IsTight (fun p => (T.place p).1.det) τ ψ ε (fun p => extra (T.place p).2 χ) a b) ∧
  Summit.Cover.HasUnitProfiles (fun p => (T.place p).1.det) τ fun ψ u => ∃ x χ, (ψ, x) ∈ s ∧
    (∀ H ∈ X.F.sqSizes, H.matrixSizes.Agree Variety.late (InvertibleMatrixClass.emb (FormsAsCovers.Cover.ClassField.sqMap le) <| x ·) (X.unit χ)) ∧ u = fun p => extra (T.place p).2 χ

variable (X) in
abbrev _root_.FormsAsCovers.Summit.Total.Surface.HasUnitMatrices {F : CoverField L} (le : F.field ≤ X.F.field) (x : ℕ → InvertibleMatrixClass F.Sq) (χ : ℕ →₀ ℝ) : Prop :=
  ∀ H ∈ X.F.sqSizes, H.matrixSizes.Agree Variety.late (InvertibleMatrixClass.emb (FormsAsCovers.Cover.ClassField.sqMap le) <| x ·) (X.unit χ)

def Serves (T : Total 𝓖 𝓗 X) (Q : BandEquationCondition L n) : Prop := ∃ (le : (CoverField.of C.cover).field ≤ X.F.field) (s : _) (L' : Lin) (_ : World L') (_ : GaussianFoundations.Sheaves L') (_ : GaussianFoundations.Places L')
  (R : Realisation C.cover L') (𝒩 : Submodule ℝ (ℕ →₀ ℝ)), Q C.labels s ∧ (∀ χ ∈ 𝒩, ∃ x, X.HasUnitMatrices le x χ) ∧
  ∀ ⦃P : Type⦄ [Limit.Divisors P] (π : P → T.P), letI c (p) := (T.place (π p)).1.det; letI u (χ p) := extra (T.place (π p)).2 χ
    IsChains c → (∀ χ, u χ ∈ Limit.units P) → ∃ B : Summit.Cover.Bands (n := Graph.base n) R C.labels S (C.q ∘ Fr) c,
      Summit.Cover.HasThetasIn c B.order (u '' 𝒩) ∧ (∀ 𝔭, (fun p => Summit.Cover.leg c 𝔭 p - step 𝔭 / fdeg (Graph.base n) * (c p).z) ∈ u '' 𝒩) ∧
        ∀ ψ, Profile ψ → ∀ ε > 0, ∃ x χ a b, (ψ, x) ∈ s ∧ X.HasUnitMatrices le x χ ∧ Summit.Cover.IsTight c B.order ψ ε (u χ) a b

variable {C D Fr S}

abbrev TotalSpaceBandData.cover {T : Total 𝓖 𝓗 X} (B : C.TotalSpaceBandData Fr S T) : LieCover Λ := ⟨C.Y, C.cover, C.lie, C.labels, C.q, C.restricts, B.L', B.R, B.rich⟩

namespace Equations
variable {ι : Type} {C : ι → LieCover Λ} {S : ι → Finset (Ideles.Place (Fld n))} (E : Equations 𝓗 Fr C S) {i j : ι} {y : ℕ → ℝ}

def Fits (i : ι) (τ : (flow (C i).labels → ℝ) →ₗ[ℝ] ℝ) (y : ℕ → ℝ) : Prop := ∀ x ∈ E.names i, τ x.1 = extra y x.2

structure _root_.FormsAsCovers.Summit.Total.AreLow (T : Total 𝓖 𝓗 X) {C : LieCover Λ} {L' : Lin} [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {R : Realisation C.cover L'} {S Fr}
    (B : Summit.Cover.Bands (n := Graph.base n) R C.labels S Fr fun p => (T.place p).1.det) (ok : (flow C.labels → ℝ) → (ℕ →₀ ℝ) → Prop) : Prop where
  thetas : Summit.Cover.HasThetasIn (fun p => (T.place p).1.det) B.order (.range fun χ p => extra (T.place p).2 χ)
  fibre (J : B.legs) : ∃ χ, ∀ p, B.base.fibre J p - (T.place p).1.det.z / fdeg (Graph.base n) = extra (T.place p).2 χ
  tight ⦃P : Type⦄ [Limit.Divisors P] (π : P → T.P) : IsChains (fun p => (T.place (π p)).1.det) → (∀ χ, (fun p => extra (T.place (π p)).2 χ) ∈ Limit.units P) →
    ∀ ψ, Profile ψ → ∀ ε > 0, ∃ χ a b, ok ψ χ ∧ Summit.Cover.IsTight (fun p => (T.place (π p)).1.det) (B.order <| π ·) ψ ε (fun p => extra (T.place (π p)).2 χ) a b

theorem exists_low {T : Total 𝓖 𝓗 X} (f : (E.surface i).Hom X) (h : ∀ r ∈ T.base, (r.1, r.2 ∘ f.index) ∈ E.allowed i) :
    ∃ B : (C i).TotalSpaceBandData Fr (S i) T, T.AreLow (C := C i) B.bands (fun ψ χ => ∃ x, (ψ, x) ∈ E.larger i ∧ x.mapDomain f.index = χ) ∧ (∀ p, IsFinite (T.place p).1.det → E.Fits i (B.bands.order p) ((T.place p).2 ∘ f.index)) ∧ ∀ {Q : BandEquationCondition L n},
      (∃ (le : (CoverField.of (C i).cover).field ≤ X.F.field) (u : _ → _), Q (C i).labels (Prod.map id u '' E.larger i) ∧ ∀ χ, ∀ H ∈ X.F.sqSizes,
        H.matrixSizes.Agree Variety.late (InvertibleMatrixClass.emb (FormsAsCovers.Cover.ClassField.sqMap le) <| u χ ·) (X.unit (χ.mapDomain f.index))) →
        (C i).Obeys T B.bands.order Q ∧ (C i).Serves Fr (S i) T Q :=
  let ⟨B, k⟩ := E.good i (fun p => ((T.place p).1.det, (T.place p).2 ∘ f.index)) (fun p => h _ (T.mem_base p)) T.places.dets
    fun χ => (T.places.mem_units _).2 ⟨(0, χ.mapDomain f.index), by simp [Period.Over.val, f.extra_comp]⟩
  ⟨⟨E.L', E.R i, E.rich i, B⟩, ⟨fun _ _ ρ m => k.2.2.1 ρ (Set.forall_mem_range.2 fun χ => by simpa only [f.extra_comp] using! m _ ⟨χ.mapDomain f.index, rfl⟩),
    fun J => let ⟨χ, e⟩ := k.2.2.2.2.1 J; ⟨χ.mapDomain f.index, by simpa only [f.extra_comp] using e⟩, fun _ _ π chains unit ψ p ε e =>
      let ⟨χ, a, b, m, tight⟩ := k.2.2.2.2.2 π chains (fun χ => by simpa only [f.extra_comp] using unit _) ψ p ε e
      ⟨_, a, b, ⟨χ, m, rfl⟩, by simpa only [f.extra_comp] using tight⟩⟩, k.1, fun ⟨le, u, q, agree⟩ => ⟨⟨le, _, q, fun ψ p ε e => let ⟨χ, a, b, m, tight⟩ := k.2.1 ψ p ε e
    ⟨u χ, _, a, b, ⟨_, m, rfl⟩, agree χ, by simpa only [f.extra_comp] using tight⟩,
    k.2.2.2.1.mono fun _ _ ⟨χ, m, e⟩ => ⟨u χ, _, ⟨_, m, rfl⟩, agree χ, by simpa only [f.extra_comp] using e⟩⟩, le, _, E.L', _, _, _, E.R i,
    (Finsupp.lmapDomain ℝ ℝ f.index).range, q, Set.forall_mem_range.2 fun χ => ⟨_, agree χ⟩, fun P _ π chains unit => by
      obtain ⟨B, -, tight, thetas, ⟨_, belts, -, legs⟩, -⟩ := E.good i (fun p => ((T.place (π p)).1.det, (T.place (π p)).2 ∘ f.index)) (fun p => h _ (T.mem_base _)) chains
        fun χ => by simpa only [f.extra_comp] using unit _
      exact ⟨B, fun _ _ ρ m => thetas ρ (Set.forall_mem_range.2 fun χ => by simpa only [f.extra_comp] using! m _ ⟨_, ⟨χ, rfl⟩, rfl⟩),
        fun 𝔭 => let ⟨χ, _, e⟩ := belts _ (legs 𝔭) 0 le_sup_right; ⟨_, ⟨χ, rfl⟩, .trans (funext fun _ => (f.extra_comp ..).symm) e.symm⟩,
        fun ψ p ε e => let ⟨χ, a, b, m, tight⟩ := tight ψ p ε e; ⟨u χ, _, a, b, ⟨_, m, rfl⟩, agree χ, by simpa only [f.extra_comp] using tight⟩⟩⟩⟩

set_option linter.defProp false in
def exists_on {T : Total 𝓖 𝓗 X} (f : (E.surface i).Hom X) (h : ∀ r ∈ T.base, (r.1, r.2 ∘ f.index) ∈ E.allowed i) := (E.exists_low f h).imp fun _ => And.right

theorem same (l : C i ≤ C j) (f : (E.surface i).Hom X) (g : (E.surface j).Hom X) (honest : X.RespectsUnitAgreement y) {P Q : Type} {c : P → Chain (Graph.base n)}
    {c' : Q → Chain (Graph.base n)} {τ τ' p q} (a : Summit.Cover.Lies c τ) (b : Summit.Cover.Lies c' τ') (e : c p = c' q)
    (u : IsFinite (c p) → E.Fits i (τ p) (y ∘ f.index)) (v : IsFinite (c' q) → E.Fits j (τ' q) (y ∘ g.index)) : Agree (C i) (C j) (τ p) (τ' q) := by
  obtain ⟨ρ, h, le, detects⟩ := E.agree l
  have up {θ} (m : θ ∈ Summit.Cover.mild _) : θ ∘ h.map ∈ Summit.Cover.mild _ := m.imp fun _ l y => h.pos_map y ▸ l _
  intro θ m co θ' eq
  obtain rfl : θ' = θ ∘ h.map := funext ((C j).surjective.forall.2 fun w => (congrFun eq w).trans (congrArg θ (h.map_q w).symm))
  by_cases fin : IsFinite (c p)
  swap; rw [a.eq_zero m fin, b.eq_zero (up m) (e ▸ fin)]
  obtain ⟨⟨A, x⟩, B, z⟩ := And.intro (a.moderate p) (b.moderate q)
  refine sub_eq_zero.1 (detects (τ' q ∘ₗ .funLeft ℝ ℝ h.map - τ p) ⟨B + A, fun θ m ε o k => (abs_sub ..).trans
    ((add_le_add (z _ (up m) ε o fun y => h.pos_map y ▸ k _) (x θ m ε o k)).trans_eq (add_mul ..).symm)⟩ (fun θ χ χ' s t k => sub_eq_zero.2 ?_) θ m co)
  refine (v (e ▸ fin) _ t).trans (.trans ?_ (u fin _ s).symm)
  rw [f.extra_comp, g.extra_comp]
  refine honest _ _ fun H m => ((g.agrees χ' H m).symm.trans (Total.agree_sqMap g.le k m).symm).trans ?_
  simpa only [← InvertibleMatrixClass.emb_comp, Total.sqMap_comp] using f.agrees χ H m

end Equations

theorem exists_cofinal (Λ : LanglandsGroupTheory.Labels W (Fld n)) : ∃ D : ℕ → LieCover Λ, (∀ k, (D k).IsStraight) ∧ ∀ C, ∀ᶠ k in atTop, C ≤ D k := by
  obtain ⟨V, v, labels⟩ := FormsAsCovers.Cover.exists_nhds_labels Λ
  have each (k : ℕ) : ∃ D : LieCover Λ, D.IsStraight ∧ ∀ w, D.q w = 1 → dist w 1 < 1 / (k + 1) := by
    obtain ⟨Y, M, f, lie, r, ker, -⟩ := Maass.Legs.ReciprocityClassField.ClassField.exists_lie_sub W (inter_mem v (Metric.ball_mem_nhds 1 (k.one_div_pos_of_nat)))
    obtain ⟨⟨Γ, q, e⟩, L', _, _, _, R, rich⟩ := And.intro (labels r lie (ker · · |>.1)) (Powers.Bands.exists_realisation_rich M)
    exact ⟨⟨Y, M, lie, Γ, q, ⟨_, r, e⟩, L', R, rich⟩, fun t => Subtype.ext ((e _).trans (f.map_real t)), fun w h => (ker w.1 ((e w).symm.trans (congrArg Subtype.val h))).2⟩
  choose D real near using each
  refine ⟨D, real, fun C => ?_⟩
  obtain ⟨U, u, few⟩ := lie_flow C.labels C.lie
  exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_ball_subset (C.q.2.tendsto' 1 1 (map_one C.q) u))).mono fun k h _ m =>
    (Subgroup.map_eq_bot_iff _).1 (few ((D k).q.1.ker.map C.q.1) (Set.image_subset_iff.2 fun w m => h (near k w m))) m

end LieCover
end FormsAsCovers.Summit
