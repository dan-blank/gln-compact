import GaussianModel.Arakelov.Digits.VanishingSections

attribute [local instance high] Pi.smul' Pi.module'
noncomputable section
namespace Arakelov.Digit.Setup
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
variable {k I : Type} [CommRing k] {d : ℕ} {X : Variety k} [e : Standard X] [base : Base X d] {S : Setup d X} {a b : X.G} {t : ℕ} {n : I → ℕ+}

section
variable {V : Type} {K : S.𝒜.Sub V}

variable (t a b K) in
def both : Submodule k (V → (X.prod X).A) :=
  (.pi .univ fun _ => (X.prod X).deg (a, b) ⊓ (diagonal X ^ t).restrictScalars k) ⊓ ⨅ φ, (sec K a).comap ((second φ).compLeft V)

theorem mem_both {f} : f ∈ both a b t K ↔ (∀ p, f p ∈ (X.prod X).deg (a, b) ∧ f p ∈ diagonal X ^ t) ∧ ∀ φ, second φ ∘ f ∈ sec K a := by simp [both]; exact fun _ => .rfl

attribute [irreducible] both

theorem mem_sec_omega [Fintype V] (P : Module.End k (V → X.A)) (mem : ∀ v, P v ∈ sec K a) (fix : ∀ v ∈ sec K a, P v = v) (p : S.Big t a) (q : S.Big t b) {v} :
    v ∈ sec (S.omega t a K) b ↔ ∃ f ∈ both a b t K, ∀ z, S.F.coords a (f z.1) z.2 = v z := by
  have iff := mem_sec_const (S := S) (a := b) (N := S.lin a K) (S.F.coord a ∘ₗ P ∘ₗ S.F.form a) (fun _ => ⟨_, mem _, rfl⟩)
    (by rintro _ ⟨v, m, rfl⟩; simp [S.F.form_coord _ (mem_sec.1 m).1, fix v m]) (v := v)
  rw [mem_sec] at iff ⊢
  constructor
  · intro ⟨deg, h⟩
    choose s m eq using (iff.1 ⟨deg, (h · |>.1)⟩).2
    have key (φ z) : second φ (S.F.gather (v ⟨z, ·⟩)) = s φ z := (S.F.second_gather ..).trans (congrFun (eq φ ▸ S.F.form_coord a (mem_sec.1 (m φ)).1) z)
    have deg' (z) := S.F.gather_deg (deg ⟨z, ·⟩)
    exact ⟨fun z => S.F.gather (v ⟨z, ·⟩), mem_both.2 ⟨fun z => ⟨deg' z, (p.mem_iff q (deg' z)).2 fun α => S.expand_gather α _ ▸ (S.mem_row α).1 (mem_near_bot.1 (h α).2 z)⟩,
      fun φ => by simpa only [Function.comp_def, key] using! m φ⟩, fun z => S.F.eq_of_cov (S.F.coords_deg (deg' _) _) (deg z) fun φ =>
        (eval_turn ..).symm.trans ((congrArg _ (key φ z.1)).trans (congrFun (eq φ) z))⟩
  · intro ⟨f, m, eq⟩
    obtain rfl := funext eq
    rw [mem_both] at m
    refine (iff.2 ⟨fun z => S.F.coords_deg (m.1 _).1 _, fun φ => ⟨_, m.2 φ, funext fun _ => eval_turn ..⟩⟩).imp_right fun h α => ⟨h α, mem_near_bot.2 fun z => (S.mem_row α).2 ?_⟩
    convert! S.jet_high α (m.1 z).2
    exact (S.expand_gather α (S.F.coords a (f z))).trans (congrArg _ (S.F.gather_coords (m.1 z).1))
end

section
variable {V : I → Type} {K : ∀ i, S.𝒜.Sub (V i)}

variable (t n K) in
def pairs (g : X.G × X.G) : AddSubgroup (∀ i, V i → (X.prod X).A) :=
  ⟨⟨⟨{f | Digits₁ (n ·) f ∧ ∀ i, f i ∈ both ((n i : ℕ) • g.1) ((n i : ℕ) • g.2) (t * n i) (K i)}, fun a b => ⟨a.1.add b.1, fun i => add_mem (a.2 i) (b.2 i)⟩⟩,
    .zero, fun _ => zero_mem _⟩, fun a => ⟨.of fun _ _ => (a.1.seq ..).neg, fun i => neg_mem (a.2 i)⟩⟩

variable [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V]

end

variable {V : ℕ+ → Type} {E : ∀ n, S.𝒜.Sub (V n)}

variable (S t) in
theorem eventually_big (g) : ∀ᶠ c : ℕ in atTop, S.Big t (g + c • S.x.deg) := eventually_le S.pos g _

end Arakelov.Digit.Setup
