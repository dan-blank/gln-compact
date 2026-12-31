import GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.PartialKoszulComplex
import GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.NarrowNetGeneration
import GaussianModel.SteinbergRankThree.Picard.Modules.Defs

noncomputable section

namespace SteinbergRankThree.Picard

open GaussianFoundations Maass RankTwoForms Half Lam Function Filter Finset Picard.Stars

theorem Stars.Acyclic.exact {L : Lin} [Ranked L] {h} {t : ℕ → Fin h → L.Map Unit Unit} {N Z} (k : Acyclic t N) (l : Acyclic t (N ⊓ Z)) :
    Modules.Exact t N Z 0 := by
  refine ⟨⊥, by simp, fun f m z => ?_⟩
  have e (f I) : Modules.koszul t f I = fun _ => diff t (f · ()) I := by ext; simp [diff_apply, Modules.koszul]
  obtain ⟨g, a, b⟩ := IsExact.quot k (Y := chains h Z) (by rwa [← InfHomClass.map_inf]) (x := (f · ())) (mem_chains.2 m) (mem_chains.2 fun I => e f I ▸ z I)
  exact ⟨fun I _ => g I, 0, zero_mem _, fun I => ⟨mem_chains.1 a I, sub_mem (e _ I ▸ mem_chains.1 b I) (zero_mem _)⟩⟩

namespace Hanging

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι Λ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Λ]
  [DecidableEq Λ] {F : Hanging ι Λ} {R : Roots K ι} {W : ι → ℝ} {S : Λ → Set Site} {L : Λ → Frame K 𝔾 Lam.Point} {w : ℝ} {μ ν : PiLine ι}

omit [Nonempty ι] in
theorem Fits.exists_framings (f : F.Fits R W S L) : ∃ (T : Λ → Framing K) (x : Λ → 𝔾), (∀ b, (T b).frame.translate (x b) = L b) ∧
    (∀ b, (T b).source.sites ⊆ S b) ∧ ∀ b, graphCostWidth * ((F.α b).peak + F.load (.inr b)) < (T b).w := by
  choose T x k using f.mem
  have e {T L : Frame K 𝔾 Lam.Point} {x} (k : T.translate x = L) : T.sites = L.sites ∧ L.width = T.width := k ▸ ⟨rfl, rfl⟩
  exact ⟨T, x, k, fun b => (e (k b)).1.trans_subset (f.subset b), fun b => lt_of_mul_lt_mul_left ((f.wide b).trans_eq (e (k b)).2) rate_pos.le⟩

theorem Fits.exact_net (f : F.Fits R W S L) {h} {q : Fin h → σ → _} (net : IsNet μ w q) (w0 : 0 < w) {A : ℕ → R.At} {d : ℕ → PiLine ι}
    (e : ∀ a ≤ h, d a = ν + (a + 1) • μ) (holds : ∀ a ≤ h, (A a).Holds W w (d a)) :
    Modules.Exact (fun a c => ((A a).op (A (a + 1)) (q c)).val) (fun a => (A a).line W w (d a) ⊓ univ.inf fun b => (L b).space)
      (fun a => F.diagonalSum₂ (A a).frame L) 0 := by
  obtain ⟨T, x, k, sub, wide⟩ := f.exists_framings
  obtain rfl : _ = L := funext k
  refine (f.acyclic (fun _ => T) x (fun _ _ => rfl) (fun _ => sub) holds .inl A (fun _ _ => rfl) (by simp) net w0 (fun a l γ => ?_)
    (T · |>.w) wide (fun _ _ _ => le_rfl) w0 ν fun a l => .of_forall fun i g z => ?_).elim Acyclic.exact
  · filter_upwards [(holds a l.le).same γ, (holds _ l).same γ] with i p q
    ext z; refine (congrFun q z).trans (.trans ?_ (congrArg (· z * _) p.symm)); simp [e a l.le, e _ l]; ring
  · simp [Line.weight, e a l, comp_def]; ring

end Hanging

end SteinbergRankThree.Picard
