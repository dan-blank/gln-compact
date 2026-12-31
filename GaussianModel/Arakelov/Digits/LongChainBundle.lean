import GaussianModel.Arakelov.Digits.Syzygy
import GaussianModel.Arakelov.Digits.ArrowsToSubbundles

noncomputable section
namespace Arakelov.Digit.Setup
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
open Fintype (card)
variable {k : Type} [CommRing k] {d l t c : ℕ} {X : Variety k} [e : Standard X] [base : Base X d] {S : Setup d X} {a b g : X.G}

theorem _root_.Arakelov.Digit.Resolved.rename {R I : Type} [CommRing R] {u : I → ℕ} {V W : I → Type} [∀ i, Fintype (V i)] [CardHasFewDigits u V] {N} {K : ∀ i, Submodule R (V i → R)}
    {L : ∀ i, Submodule R (W i → R)} (h : Resolved u N L) (φ : ∀ i, W i ≃ V i) (iff : ∀ i v, v ∈ K i ↔ v ∘ φ i ∈ L i) : Resolved u N K :=
  h.retract ⟨fun i => .funLeft R R (φ i), fun i => .funLeft R R (φ i).symm, 0, .index _, .index _, .zero, by simp [iff, LinearMap.funLeft, Function.comp_def, ← Pi.zero_def]⟩

variable {U W : ℕ+ → Type} [∀ n, Fintype (U n)] [CardHasFewDigits (fun n : ℕ+ => n) U] {T : Fin (l + 1) → ℕ}

variable (S) in
structure Spans (c r : ℕ) (T : Fin (l + 1) → ℕ) (f : ∀ n : ℕ+, Matrix (U n) (Fin l → S.F.V ((n : ℕ) • S.leg c)) (X.prod X).A) : Prop where
  maps : Maps (X.prod X) (fun n => n) (fun n : ℕ+ => ((n : ℕ) • r • S.x.deg, (n : ℕ) • r • S.x.deg)) f
  mem {n : ℕ+} {g b : X.G} {y : _} (p : U n) : S.High c g → S.High c b → y ∈ (X.prod X).deg ((n : ℕ) • g, (n : ℕ) • b) →
    S.F.Ker (T · * n) ((n : ℕ) • (g + r • S.x.deg)) ((n : ℕ) • (b + r • S.x.deg)) (y • f n p)
  out : ∃ m : ℕ, ∀ {J : Type} (n : J → ℕ+) {g b v}, Above m 0 g → Above m 0 b → S.High c g → S.High c b → Digits₁ (n ·) v →
    (∀ j, S.F.Ker (T · * n j) ((n j : ℕ) • (g + r • S.x.deg)) ((n j : ℕ) • (b + r • S.x.deg)) (v j)) →
    ∃ y, Digits₁ (n ·) y ∧ ∀ j, (∀ p, y j p ∈ (X.prod X).deg ((n j : ℕ) • g, (n j : ℕ) • b)) ∧ y j ᵥ* f (n j) = v j

variable {r : ℕ} {f : ∀ n : ℕ+, Matrix (U n) (Fin l → S.F.V ((n : ℕ) • S.leg c)) (X.prod X).A}

theorem Spans.count [∀ n, Fintype (W n)] [CardHasFewDigits (fun n : ℕ+ => n) W] {f : ∀ n, Matrix (U n) (W n) _} (φ : ∀ n, _ ≃ W n) (h : S.Spans c r T fun n => (f n).submatrix id (φ n))
    (ample : S.Ample t c) (le : ∀ j, T j ≤ t) (hU : ∃ C, ∀ n : ℕ+, card (U n) ≤ C * n ^ (l * d)) {p q : X.G × X.G}
    (hp : p = (a - r • S.x.deg, b - r • S.x.deg)) (hq : q = (a, b)) (g) : ∀ᶠ m : ℕ in atTop, ∀ᶠ w in S.joint,
      letI A := Arrow.push (X := X) (Y := X) ⟨p, q, f⟩ S.F (g + m • S.x.deg)
      A.Fits S.x w.T w.c (l * d + d) ∧ w.ν (l * d + d) A = w.val (l * d + d) fun n => ⟨S.towers (g + a + m • S.x.deg) c T n, (n : ℕ) • b⟩ := by
  classical
  subst hp hq
  obtain ⟨M, out⟩ := h.out
  have large (g) : ∀ᶠ m : ℕ in atTop, Above M 0 (g + m • S.x.deg) ∧ S.High c (g + m • S.x.deg) :=
    (eventually_le S.pos g _).and ((eventually_le S.pos (g - S.leg c) 0).mono fun _ h => by rwa [sub_add_eq_add_sub] at h)
  refine (large (g + (a - r • S.x.deg))).mono fun m p => ?_
  rw [add_right_comm] at p
  suffices ∀ a a' a'', Above M 0 a ∧ S.High c a → a + r • S.x.deg = a' → a' = a'' → ∀ᶠ w in S.joint,
      letI A : Arrow X := ⟨b - r • S.x.deg, b, fun n : ℕ+ => Matrix.comp _ _ _ _ _ ((f n).map (S.F.push ((n : ℕ) • a) ((n : ℕ) • a')))⟩
      A.Fits S.x w.T w.c (l * d + d) ∧ w.ν (l * d + d) A = w.val (l * d + d) fun n => ⟨S.towers a'' c T n, (n : ℕ) • b⟩ from this _ _ _ p (by dsimp only; module) (add_right_comm ..)
  rintro a _ _ ⟨aa, ha⟩ rfl rfl
  have ha' := ha.add (S.nonneg r)
  let ψ (n : ℕ+) := (φ n).prodCongr (.refl (S.F.V ((n : ℕ) • (a + r • S.x.deg))))
  have bundle := ((ample.positive le ha').rename ψ).1
  obtain ⟨F, eF⟩ : ∃ F, F = fun n : ℕ+ => Matrix.comp _ _ _ _ _ ((f n).map (S.F.push ((n : ℕ) • a) ((n : ℕ) • (a + r • S.x.deg)))) := ⟨_, rfl⟩
  have entry (n p q) : F n p q = S.F.coords _ (left (S.F.vec _ p.2) * f n p.1 q.1) q.2 := eF ▸ rfl
  have maps := h.1.submatrix (fun _ => id) (φ · |>.symm)
  simp only [submatrix_submatrix, Equiv.self_comp_symm, Function.comp_id, submatrix_id_id] at maps
  obtain ⟨j, ⟨ab, hb⟩, E, mE, sE, range⟩ := ((large 0).and (bundle.eventually_range (.smul .refl (r • S.x.deg)))).exists
  have big := ample.large (hb.add (S.nonneg r)) le_rfl
  have into (n α v) : S.𝒜.lin α (F n) v ∈ S.rename (ψ n) (S.towers _ c T n) α := lin_mem (fun p => by
    obtain ⟨u, deg, unit⟩ := S.𝒜.unit α _ (ab.smul n).nonneg
    refine (Submodule.smul_mem_iff_of_isUnit _ unit).1 (Submodule.mem_comap.2 ?_)
    convert (mem_sec.1 ((ample.sec le ha' big).2 ⟨_, h.mem p.1 ha hb (mul_deg (left_deg (S.F.vec_mem _ p.2)) (right_deg deg)), rfl⟩)).2 α using 1
    ext; simp [entry, ψ, Frame.coords, mul_right_comm _ (right u), mul_comm (S.π α u)]) v
  choose v ker co using fun i : Σ n : ℕ+, S.𝒜.ι × W n × S.F.V ((n : ℕ) • (a + r • S.x.deg)) =>
   (ample.sec le ha' big).1 (sec_rename.1 (mem_sec.2 ⟨fun z => by convert mE.2 i.1 i.2 z using 2; module,
    fun α => (congrFun (range i.1) α).le ⟨Pi.single i.2 1, single_one_vecMul ..⟩⟩ : E i.1 i.2 ∈ sec (S.rename (ψ i.1) _) _))
  obtain ⟨y, hy, spec⟩ := out Sigma.fst aa ab ha hb (S.digits_of_coords (ker · |>.1) ((congrArg _ (funext co)).mpr (.of fun _ _ => mE.1.seq ..))) ker
  let Y (n) : Matrix _ (U n × _) X.A := .of fun i p => S.F.coords ((n : ℕ) • a) (y ⟨n, i⟩ p.1) p.2
  have mul (n) : Y n * F n = E n := funext fun i => funext <| (ψ n).surjective.forall.2 fun z => .trans (by
    rw [← (spec _).2, mul_apply, Fintype.sum_prod_type]
    refine .trans (sum_congr rfl fun p _ => ?_) (map_sum ..).symm
    conv_rhs => rw [← S.F.gather_coords ((spec ⟨n, i⟩).1 p)]
    simp only [Frame.gather_eq, sum_mul, map_sum, mul_right_comm _ (right _), eval_right, entry]
    exact sum_congr rfl fun _ _ => mul_comm ..) (congrFun (co ⟨n, i⟩) z)
  have eq (n) : S.𝒜.range (F n) = S.rename (ψ n) (S.towers _ c T n) :=
    le_antisymm (fun α _ ⟨v, e⟩ => e ▸ into n α v) (range n ▸ mul n ▸ fun α _ ⟨v, e⟩ => ⟨_, (Atlas.lin_mul ..).symm.trans e⟩)
  have split : S.Split (fun n => n) (b - r • S.x.deg) b F := ⟨⟨eF ▸ .of fun _ _ _ => S.F.push_digits _ _ (.smul .refl _) (.smul .refl _) (maps.1.seq ..),
    fun n p q => entry .. ▸ S.F.coords_deg (mul_deg (left_deg (S.F.vec_mem _ p.2)) (maps.2 n p.1 q.1) rfl) _⟩, fun α => have ⟨s, tidy, e⟩ := sE α
      ⟨fun n => S.𝒜.lin α (Y n) ∘ₗ s n, (Tidy.vecMul (.map (.of fun e i _ => S.F.coords_digits _ (.smul .refl _) (hy.seq (fun j => ⟨e j, i j⟩) _)) _)).comp tidy, fun n v => by
        obtain ⟨u, k⟩ := (congrFun (range n) α).ge (into n α v)
        rw [LinearMap.comp_apply, ← Atlas.lin_mul, mul, ← k, e]⟩⟩
  have size {V : ℕ+ → Type} [∀ n, Fintype (V n)] (g) : (∃ C, ∀ n : ℕ+, card (V n) ≤ C * n ^ (l * d)) → ∃ C, ∀ n : ℕ+, card (V n × S.F.V ((n : ℕ) • g)) ≤ C * n ^ (l * d + d) :=
    fun ⟨C, x⟩ => have ⟨B, y⟩ := S.size_leg g; ⟨C * B, fun n => (Fintype.card_prod ..).trans_le ((Nat.mul_le_mul (x n) (y n)).trans_eq (by ring))⟩
  filter_upwards [split.count (size _ hU) (size _ (by simpa only [← Fintype.card_congr (φ _)] using S.size_legs _ l)),
    tendsto_joint.eventually (count_equiv (b := b) ψ bundle (ample.positive le ha').1 .refl fun _ _ _ => .rfl)] with w x y
  simp only [eq] at x
  exact eF ▸ x.imp_right (·.trans (@y _ id (.of_forall fun _ => rfl) ⟨(size (V := W) _ (by simpa only [← Fintype.card_congr (φ _)] using S.size_legs _ l)).imp fun _ => .of_forall⟩))

end Arakelov.Digit.Setup
