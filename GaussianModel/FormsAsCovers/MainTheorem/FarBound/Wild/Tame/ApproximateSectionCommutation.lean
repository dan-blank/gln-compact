import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.NullVectorImage

noncomputable section

namespace FormsAsCovers.Summit.Far.Tame

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set _root_.FormsAsCovers.Summit.Near
open Submodule (span)
open Free (κ pad vec FreeAmbientModule rows)

local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {n : Deg H → ℕ} {R : Matrices Y.all 𝕋.base.C n}
  {a b c h u : Deg H} {r : ℝ} {pos : 0 < r} {σ : I → Y.Fn} {U : P → ℝ}

namespace Seed
variable (t : Seed R h pos) {q : I}

def Fresh (q : I) (b : Deg H) (s : Y.Ring) : Prop := Lies (range TestsBoundedBy.odd) s ∧ ∀ k i, Commute (ev (ev k)) ((R.act h b s *ᵥ t.ξ q) i)

def fresh (q : I) (b : Deg H) := span 𝕋.base.Cᵐᵒᵖ (t.pair q b '' {s | t.Fresh q b s})

def Sends (σ : I → Y.Fn) (b : Deg H) (v : FreeAmbientModule 𝕋.base pos) (w : Fin (n b) → 𝕋.base.flat.C) : Prop :=
  ∃ U Q z, X.Near U Q ∧ (∀ q, z q ∈ span 𝕋.base.Cᵐᵒᵖ (ev '' (od '' pad 𝕋.base Q q))) ∧ vec _ pos z = v ∧ ∃ x : I → _, (∀ q, x q ∈ t.fresh q b) ∧
    Shares (ev.comp (od.comp 𝕋.change.hom.toRingHom)) (fun q => ev (od (𝕋.change.hom (σ q))) * z q - (x q).1) ∧ (fun i => lim (x · |>.2 i)) = w

def rel (σ : I → Y.Fn) (b : Deg H) : Submodule 𝕋.base.flat.Cᵐᵒᵖ (FreeAmbientModule 𝕋.base pos × (Fin (n b) → 𝕋.base.flat.C)) where
  carrier := {x | t.Sends σ b x.1 x.2}
  zero_mem' := ⟨0, _, 0, .zero, fun _ => zero_mem _, map_zero _, 0, fun _ => zero_mem _, Shares.zero.dvd (by simp), funext fun _ => map_zero lim⟩
  add_mem' := by
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨U, Q, z, h, m, rfl, x, g, s, rfl⟩ ⟨V, R, z', k, n, rfl, x', g', s', rfl⟩
    have mono {Q R} (l : Q ≤ R) (q) : span 𝕋.base.Cᵐᵒᵖ (ev '' (od '' pad 𝕋.base Q q)) ≤ span _ (ev '' (od '' pad 𝕋.base R q)) :=
      Submodule.span_mono (image_mono (image_mono (image_mono ((𝕋.base.variety _).pad_mono (l _)))))
    exact ⟨_, _, z + z', h.sup k, fun q => add_mem (mono le_sup_left q (m q)) (mono le_sup_right q (n q)), map_add .., x + x', fun q => add_mem (g q) (g' q),
      (s.add s').dvd fun q => dvd_of_eq (by simp only [Pi.add_apply, Prod.fst_add, mul_add, add_sub_add_comm]), funext fun _ => map_add lim ..⟩
  smul_mem' := by
    rintro c ⟨_, _⟩ ⟨U, Q, z, h, m, rfl, x, g, s, rfl⟩
    obtain ⟨c, rfl⟩ := (op_surjective.comp (mk₃_surjective (R := 𝕋.base.C))) c
    exact ⟨U, Q, _, h, fun q => Submodule.smul_mem _ (op (regroup⁻¹ • c q)) (m q), (Free.op_vec ..).symm, _, fun q => Submodule.smul_mem _ (op (regroup⁻¹ • c q)) (g q),
      s.dvd fun q => ⟨emb _ _ (regroup⁻¹ • c q), by rw [sub_mul, mul_assoc]; rfl⟩,
      funext fun i => (map_mul lim (x · |>.2 i) (regroup⁻¹ • c ·)).trans (congrArg _ (eq_inv_smul_iff.1 (smul_mk₃ ..).symm))⟩

variable {t}

end Seed

end FormsAsCovers.Summit.Far.Tame
