import GaussianModel.Ramanujan.Variety.Koszul.Depth
import GaussianModel.Ramanujan.Variety.Koszul.LocalCohomologyShift
import GaussianModel.Ramanujan.Variety.Smooth.FlatOn

namespace RamanujanBound.Variety
open Finset CategoryTheory Function Filter Variety.Mod

variable {k : Type} [CommRing k] {X : Variety k} {M : X.Mod} {g h : X.G} {n D i : ℕ} {s : Fin n → X.Form}

namespace RegularSeq
variable (reg : X.RegularSeq M (.ofFn fun i => (s i).val))
include reg

section
variable {P : ℕ → X.Mod → Prop} (zero : ∀ Q : X.Mod, Subsingleton Q → P 0 Q)
  (step : ∀ p ≤ n, ∀ (Q Q' : X.Mod) (f : Q ⟶ M.koszul s p) (f' : M.koszul s p ⟶ Q'),
    X.InjOn .univ f.hom → Function.Exact f.hom f'.hom → Surjective f'.hom → P p Q → P (p + 1) Q')
include zero step

theorem exists_syzygy (p : ℕ) (hp : p ≤ n) : ∃ (Q : X.Mod) (f : Q ⟶ M.koszul s p), P p Q ∧ X.InjOn .univ f.hom ∧
    ∀ c, (∃ b, Koszul.d (fun i => (s i).val) b = M.pad s p c) ↔ ∃ q, f q = c := by
  induction p with
  | zero =>
    refine ⟨_, incl _ ⊥, zero _ (inferInstanceAs (Subsingleton (⊥ : Submodule X.A _))), .of_injective Subtype.val_injective, fun c => ⟨fun ⟨b, e⟩ => ?_, ?_⟩⟩
    · exact ⟨⟨c, (one_smul X.A c).symm.trans (smul_eq_zero_of_d (e.trans (one_smul ..).symm))⟩, rfl⟩
    · rintro ⟨⟨_, rfl⟩, rfl⟩
      exact ⟨0, (map_zero _).trans (map_zero _).symm⟩
  | succ p ih =>
    obtain ⟨Q, f, hQ, inj, im⟩ := ih (by omega)
    refine ⟨coker f, desc (M.koszulD s p) f.hom.range fun c hc => ?_, step p (by omega) _ _ f (toQuot _ _) inj f.hom.exact_map_mkQ_range
      (Submodule.mkQ_surjective _) hQ, X.injOn_iff.2 fun x _ => (Submodule.mkQ_surjective _).forall.2 fun c z => ?_, fun c => ⟨fun ⟨b, e⟩ => ?_, ?_⟩⟩
    · obtain ⟨b, e⟩ := (im c).2 hc
      exact koszulD_eq_zero.2 (by rw [← e, Koszul.d_d])
    · obtain ⟨a, ha, b, e⟩ := reg.exists_d_eq x (koszulD_eq_zero.1 z) (pad_of_ne c (by simp; omega))
      exact ⟨a, ha, (Submodule.Quotient.mk_eq_zero _).2 ((im (a • c)).1 ⟨b, e.trans (map_smul ..).symm⟩)⟩
    · obtain ⟨b, e⟩ := exists_koszulD (e.trans (one_smul X.A _).symm)
      exact ⟨Submodule.Quotient.mk b, e.trans (one_smul ..)⟩
    · rintro ⟨⟨b⟩, rfl⟩
      exact ⟨_, (pad_koszulD b).symm⟩

theorem koszul_induction : P (n + 1) ((M.modIdeal (.span (.range fun i => (s i).val))).twist (∑ i, (s i).deg)) := by
  obtain ⟨Q, f, hQ, inj, im⟩ := reg.exists_syzygy zero step (Fintype.card (Fin n)) (by simp)
  simpa only [Fintype.card_fin] using step _ (by simp) _ _ f (M.fromKoszul s) inj (fun c => (exact_fromKoszul c).trans (im c)) fromKoszul_surjective hQ

end

theorem H_modIdeal_eq_bot {I : Ideal X.A} [X.Homog I] (hI : I = .span (.range fun i => (s i).val))
    (h : ∀ T : Finset (Fin n), (M.H (i + #T)).deg (g - ∑ j ∈ T, (s j).deg) = ⊥) : ((M.modIdeal I).H i).deg g = ⊥ := by
  subst hI
  have twist (M : X.Mod) {e i a b} (h : a + e = b) : ((M.twist e).H i).deg a = ⊥ ↔ (M.H i).deg b = ⊥ := h ▸ (M.cohomologyDegreePart_twist e i a).congr_left
  refine (twist _ (sub_add_cancel g (∑ j, (s j).deg))).1
    (reg.koszul_induction (P := fun p Q => ∀ j, j + p = i + n + 1 → (Q.H j).deg (g - ∑ j, (s j).deg) = ⊥)
    (fun Q _ _ _ => (Submodule.eq_bot_iff _).2 fun c _ => Null.of_subsingleton.H_eq_zero c) (fun p _ Q Q' f f' a b c hQ j e => ?_) i rfl)
  refine (ShortExact.of_on a (.of_exact b) (.of_surjective c)).bot₃ (H_pi_eq_bot.2 fun T => ?_) (hQ _ (by omega))
  obtain rfl : j = i + #T.1ᶜ := by rw [card_compl, Fintype.card_fin]; omega
  exact (twist M (by rw [← sum_add_sum_compl T.1]; abel)).2 (h T.1ᶜ)

end RegularSeq

end RamanujanBound.Variety
