import Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
import Functoriality.SmallRank.EtaleCohomology.Foundations.Devissage
import Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Functoriality.SmallRank.EtaleCohomology.Sections.GlobalSections
import Functoriality.SmallRank.EtaleCohomology.Sections.LocallyConstantFunctions
import Functoriality.SmallRank.EtaleCohomology.Sections.ConstantSheaf
import Functoriality.SmallRank.EtaleCohomology.Foundations.DerivedAdjunction
import Functoriality.SmallRank.EtaleCohomology.Sections.EtaleSectionsNaturality
import Functoriality.SmallRank.EtaleCohomology.Sections.EtaleSections
import Functoriality.SmallRank.EtaleCohomology.Limits.AbelianGroupSystems
import Functoriality.SmallRank.EtaleCohomology.Pushforward.NeighbourhoodBase
import Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleLocal
import Functoriality.SmallRank.EtaleCohomology.Pushforward.MayerVietorisSquare
import Functoriality.SmallRank.EtaleCohomology.Pushforward.MayerVietoris
import Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleBaseChange
import Functoriality.SmallRank.EtaleCohomology.Pushforward.ExtensionByZero
import Functoriality.SmallRank.EtaleCohomology.WeilCohomology.SkyscraperProducts
import Functoriality.SmallRank.EtaleCohomology.StrictHenselization.Cohomology
import Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
namespace DerivedArrowOver
theorem ofD₀_bij (K L : D Λ X) : Function.Bijective (ofD₀ : (L ⟶ K) → _) :=
  (ofD_bijective K L 0).comp (ShiftedHom.homEquiv 0 rfl).bijective
theorem ofD₀_comp {K L M : D Λ X} (a : L ⟶ K) (b : M ⟶ L) :
    (ofD₀ a).comp (ofD₀ b) (𝟙 X) 0 = ofD₀ (b ≫ a) := by
  unfold ofD₀
  rw [ofD_comp _ _ (add_zero 0), ShiftedHom.mk₀_comp_mk₀]
end DerivedArrowOver
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

def postcompAddHom {S T : SmallScheme₂} (e : S ⟶ T) {J : D Λ S} {A B : D Λ T} {p : ℤ} (ψ : DerivedArrowOver (𝟙 T) p A B) (m m' : ℤ)
    (hm : m + p = m') : DerivedArrowOver e m J A →+ DerivedArrowOver e m' J B :=
  AddMonoidHom.mk' (fun x => x.comp ψ e m' (by simp) hm) (fun _ _ => DerivedArrowOver.add_comp _ _ _ _ _)

section ex
variable {S T : SmallScheme₂} {K₁ K₂ K₃ : D Λ T} (Tr : Tri K₁ K₂ K₃) (e : S ⟶ T) (J : D Λ S)
theorem exact_postcomp_second (m : ℤ) : Function.Exact (postcompAddHom (J := J) e Tr.b m m (add_zero m)) (postcompAddHom e Tr.a m m (add_zero m)) := by
  intro x; constructor
  · intro hx; obtain ⟨y, hy⟩ := Tr.hom_pullback_exact_two e m J x hx; exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    show (y.comp Tr.b e m).comp Tr.a e m = 0
    rw [DerivedArrowOver.comp_assoc y Tr.b Tr.a (fg := 𝟙 T) (by simp) (by simp) (by simp) (add_zero m) (add_zero 0) (add_zero m),
      Tr.b_a, DerivedArrowOver.comp_zero]
theorem exact_postcomp_first (m m' : ℤ) (hm : m + 1 = m') :
    Function.Exact (postcompAddHom (J := J) e Tr.a m m (add_zero m)) (postcompAddHom e Tr.c m m' hm) := by
  intro x; constructor
  · intro hx; obtain ⟨y, hy⟩ := Tr.hom_pullback_exact_one e m m' hm J x hx; exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    show (y.comp Tr.a e m).comp Tr.c e m' = 0
    rw [DerivedArrowOver.comp_assoc y Tr.a Tr.c (fg := 𝟙 T) (by simp) (by simp) (by simp) (add_zero m) (zero_add 1) hm,
      Tr.a_c, DerivedArrowOver.comp_zero]
theorem exact_postcomp_third (m m' : ℤ) (hm : m + 1 = m') :
    Function.Exact (postcompAddHom (J := J) e Tr.c m m' hm) (postcompAddHom e Tr.b m' m' (add_zero m')) := by
  intro x; constructor
  · intro hx; obtain ⟨y, hy⟩ := Tr.triangle_coexact_third e m m' hm J x hx; exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    show (y.comp Tr.c e m').comp Tr.b e m' = 0
    rw [DerivedArrowOver.comp_assoc y Tr.c Tr.b (fg := 𝟙 T) (by simp) (by simp) (by simp) hm (add_zero 1) (add_zero m'),
      Tr.c_b, DerivedArrowOver.comp_zero]
end ex

section good
variable {T T' : SmallScheme₂} {f : T' ⟶ T} {n : ℤ} {K' : D Λ T'} {K : D Λ T} (φ : DerivedArrowOver f n K' K)
def compArrowAddHom (M : D Λ T) (m k : ℤ) (hk : n + m = k) : DerivedArrowOver (𝟙 T) m K M →+ DerivedArrowOver f k K' M :=
  AddMonoidHom.mk' (fun x => φ.comp x f k (by simp) hk) (fun _ _ => DerivedArrowOver.comp_add _ _ _ _ _)
def Good3e (M : D Λ T) : Prop := ∀ m k (hk : n + m = k), Function.Bijective (compArrowAddHom φ M m k hk)

theorem postcompAddHom_comp_compArrowAddHom {A B : D Λ T} {p : ℤ} (ψ : DerivedArrowOver (𝟙 T) p A B) (m m' k k' : ℤ) (hm : m + p = m') (hk : n + m = k)
    (hk' : k + p = k') (hk'' : n + m' = k') :
    (postcompAddHom f ψ k k' hk').comp (compArrowAddHom φ A m k hk) = (compArrowAddHom φ B m' k' hk'').comp (postcompAddHom (𝟙 T) ψ m m' hm) := by
  ext x
  exact DerivedArrowOver.comp_assoc φ x ψ (by simp) (by simp) (by simp) hk hm hk'

variable {K₁ K₂ K₃ : D Λ T} (Tr : Tri K₁ K₂ K₃)
include Tr in
theorem five₃3e (g₁ : Good3e φ K₁) (g₂ : Good3e φ K₂) : Good3e φ K₃ := fun m k hk =>
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (f₁ := postcompAddHom (𝟙 T) Tr.a (m - 1) (m - 1) (add_zero _)) (f₂ := postcompAddHom (𝟙 T) Tr.c (m - 1) m (by omega))
    (f₃ := postcompAddHom (𝟙 T) Tr.b m m (add_zero _)) (f₄ := postcompAddHom (𝟙 T) Tr.a m m (add_zero _))
    (g₁ := postcompAddHom f Tr.a (k - 1) (k - 1) (add_zero _)) (g₂ := postcompAddHom f Tr.c (k - 1) k (by omega))
    (g₃ := postcompAddHom f Tr.b k k (add_zero _)) (g₄ := postcompAddHom f Tr.a k k (add_zero _))
    (i₁ := compArrowAddHom φ K₂ (m - 1) (k - 1) (by omega)) (i₂ := compArrowAddHom φ K₁ (m - 1) (k - 1) (by omega))
    (i₃ := compArrowAddHom φ K₃ m k hk) (i₄ := compArrowAddHom φ K₂ m k hk) (i₅ := compArrowAddHom φ K₁ m k hk)
    (postcompAddHom_comp_compArrowAddHom φ _ _ _ _ _ _ _ _ _) (postcompAddHom_comp_compArrowAddHom φ _ _ _ _ _ _ _ _ _) (postcompAddHom_comp_compArrowAddHom φ _ _ _ _ _ _ _ _ _) (postcompAddHom_comp_compArrowAddHom φ _ _ _ _ _ _ _ _ _)
    (exact_postcomp_first Tr _ _ _ _ _) (exact_postcomp_third Tr _ _ _ _ _) (exact_postcomp_second Tr _ _ _)
    (exact_postcomp_first Tr _ _ _ _ _) (exact_postcomp_third Tr _ _ _ _ _) (exact_postcomp_second Tr _ _ _)
    (g₂ _ _ _).2 (g₁ _ _ _) (g₂ _ _ _) (g₁ _ _ _).1

include Tr in
theorem five₂3e (g₁ : Good3e φ K₁) (g₃ : Good3e φ K₃) : Good3e φ K₂ := fun m k hk =>
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (f₁ := postcompAddHom (𝟙 T) Tr.c (m - 1) m (by omega)) (f₂ := postcompAddHom (𝟙 T) Tr.b m m (add_zero _))
    (f₃ := postcompAddHom (𝟙 T) Tr.a m m (add_zero _)) (f₄ := postcompAddHom (𝟙 T) Tr.c m (m + 1) rfl)
    (g₁ := postcompAddHom f Tr.c (k - 1) k (by omega)) (g₂ := postcompAddHom f Tr.b k k (add_zero _))
    (g₃ := postcompAddHom f Tr.a k k (add_zero _)) (g₄ := postcompAddHom f Tr.c k (k + 1) rfl)
    (i₁ := compArrowAddHom φ K₁ (m - 1) (k - 1) (by omega)) (i₂ := compArrowAddHom φ K₃ m k hk)
    (i₃ := compArrowAddHom φ K₂ m k hk) (i₄ := compArrowAddHom φ K₁ m k hk) (i₅ := compArrowAddHom φ K₃ (m + 1) (k + 1) (by omega))
    (postcompAddHom_comp_compArrowAddHom φ _ _ _ _ _ _ _ _ _) (postcompAddHom_comp_compArrowAddHom φ _ _ _ _ _ _ _ _ _) (postcompAddHom_comp_compArrowAddHom φ _ _ _ _ _ _ _ _ _) (postcompAddHom_comp_compArrowAddHom φ _ _ _ _ _ _ _ _ _)
    (exact_postcomp_third Tr _ _ _ _ _) (exact_postcomp_second Tr _ _ _) (exact_postcomp_first Tr _ _ _ _ _)
    (exact_postcomp_third Tr _ _ _ _ _) (exact_postcomp_second Tr _ _ _) (exact_postcomp_first Tr _ _ _ _ _)
    (g₁ _ _ _).2 (g₃ _ _ _) (g₁ _ _ _) (g₃ _ _ _).1

theorem good_of_isCartesianOfDegree {C₁ C₂ : D Λ T} {ψ : DerivedArrowOver (𝟙 T) 0 C₂ C₁} (hψ : ψ.IsCartesianOfDegree) (g : Good3e φ C₁) : Good3e φ C₂ := by
  intro m k hk
  have top := hψ.bij (𝟙 T) (𝟙 T) (by simp) m m (add_zero m) K
  have bot := hψ.bij f f (by simp) k k (add_zero k) K'
  have e : (fun y : DerivedArrowOver f k K' C₂ => y.comp ψ f k (by simp) (add_zero k)) ∘ (compArrowAddHom φ C₂ m k hk) =
      (compArrowAddHom φ C₁ m k hk) ∘ (fun x => x.comp ψ (𝟙 T) m (by simp) (add_zero m)) :=
    funext fun x => DerivedArrowOver.comp_assoc φ x ψ (by simp) (by simp) (by simp) hk (add_zero m) (add_zero k)
  exact (Function.Bijective.of_comp_iff' bot _).1 (by rw [e]; exact (g m k hk).comp top)
end good

theorem acyc_iff_bijective_comp {S S' : SmallScheme₂} {g : S' ⟶ S} {n : ℤ} {A : D Λ S'} {B : D Λ S} (ψ : DerivedArrowOver g n A B) :
    ψ.Acyc ↔ ∀ m k (hk : n + m = k), Function.Bijective fun c : EtaleHypercohomology B m => ψ.comp c g k (by simp) hk := by
  have hU : ∀ k, Function.Bijective fun y : EtaleHypercohomology A k => y.comp (DerivedArrowOver.u g) g k (by simp) (add_zero k) :=
    fun k => (DerivedArrowOver.cst_isCartesianOfDegree _).bij (𝟙 _) g (by simp) k k (add_zero k) _
  have e : ∀ m k (hk : n + m = k), (fun c : EtaleHypercohomology B m => ψ.comp c g k (by simp) hk) =
      (fun y : EtaleHypercohomology A k => y.comp (DerivedArrowOver.u g) g k (by simp) (add_zero k)) ∘ (fun c => ψ.act c k hk) :=
    fun m k hk => funext fun c => (DerivedArrowOver.act_comp_u ψ c hk).symm
  constructor
  · intro H m k hk; rw [e]; exact (hU k).comp (H m k hk)
  · intro H m k hk; exact (Function.Bijective.of_comp_iff' (hU k) _).1 (by rw [← e]; exact H m k hk)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
theorem exists_isCartesianOfDegree_shift (L : D Λ X) (m : ℤ) : ∃ (L₀ : D Λ X) (e : DerivedArrowOver (𝟙 X) m L L₀), e.IsCartesianOfDegree :=
  ⟨L⟦m⟧, DerivedArrowOver.ofD (𝟙 (L⟦m⟧) : L⟦m⟧ ⟶ L⟦m⟧), ofD_isCartesianOfDegree _ (inferInstanceAs (IsIso (𝟙 (L⟦m⟧))))⟩
theorem isPush_of_isPush_comp_cartesian {f : X ⟶ Y} {n m k : ℤ} {K : D Λ X} {L L₂ : D Λ Y} (φ : DerivedArrowOver f n K L)
    (e : DerivedArrowOver (𝟙 Y) m L L₂) (he : e.IsCartesianOfDegree) (hk : n + m = k) (h : (φ.comp e f k).IsPush) : φ.IsPush := by
  obtain ⟨d, hd, h1, -⟩ := DerivedArrowOver.IsCartesianOfDegree.exists_inv he (-m) (by omega)
  have := h.comp (DerivedArrowOver.IsCartesianOfDegree.isPush hd) (fg := f) (k := n) (by simp) (by omega)
  rwa [DerivedArrowOver.comp_assoc φ e d (ef := f) (fg := 𝟙 Y) (efg := f) (a := k) (b := 0) (c := n) (by simp)
    (by simp) (by simp) hk (by omega) (by omega), h1, DerivedArrowOver.comp_id] at this
theorem push_unique {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L L₂ : D Λ Y} {φ : DerivedArrowOver f n K L} {φ₂ : DerivedArrowOver f n K L₂}
    (h : φ.IsPush) (h₂ : φ₂.IsPush) : ∃ e : DerivedArrowOver (𝟙 Y) 0 L L₂, e.IsCartesianOfDegree ∧ φ.comp e f n = φ₂ := by
  obtain ⟨e, he⟩ := (h 0 n (by omega) L₂).2 φ₂
  replace he : φ.comp e f n = φ₂ := he
  have h₁ : (φ.comp e f n).IsPush := by rw [he]; exact h₂
  exact ⟨e, (DerivedArrowOver.isPush_iff_isCartesianOfDegree e).1 (DerivedArrowOver.IsPush.of_comp _ _ h₁ h), he⟩
theorem push_isGE {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (h : φ.IsPush) (a : ℤ)
    [K.IsGE a] : L.IsGE a := by
  obtain ⟨L₀, φ₀, g₀, h₀⟩ := DerivedArrowOver.exists_push f K a
  obtain ⟨e, he, -⟩ := push_unique h h₀
  exact EtaleCohomologyTheory.IsCartesianOfDegree.isGE he a a (add_zero a)
theorem push_tri {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃) (h₁ : Bdd K₁) (h₂ : Bdd K₂) {f : X ⟶ Y} {L : D Λ Y}
    {φ : DerivedArrowOver f 0 K₂ L} (hφ : φ.IsPush) :
    ∃ (L₁ L₃ : D Λ Y) (T' : Tri L₁ L L₃) (φ₁ : DerivedArrowOver f 0 K₁ L₁) (φ₃ : DerivedArrowOver f 0 K₃ L₃),
      Tri.Arr T T' f φ₁ φ φ₃ ∧ φ₁.IsPush ∧ φ₃.IsPush := by
  obtain ⟨L₁, L₂, L₃, T₀, φ₁, φ₂, φ₃, A, p1, p2, p3⟩ := T.exists_push f h₁ h₂
  obtain ⟨e, he, hφe⟩ := push_unique hφ p2
  obtain ⟨T', B⟩ := Tri.exists_pull T₀ (𝟙 Y) (DerivedArrowOver.id L₁) e (DerivedArrowOver.id L₃) (DerivedArrowOver.id_isCartesianOfDegree _) he (DerivedArrowOver.id_isCartesianOfDegree _)
  have ba : T'.a = e.comp T₀.a (𝟙 Y) 0 := by have := B.a; rwa [DerivedArrowOver.comp_id] at this
  have bc : T'.c = T₀.c := by have := B.c; rwa [DerivedArrowOver.comp_id, DerivedArrowOver.id_comp] at this
  have bb : T'.b.comp e (𝟙 Y) 0 = T₀.b := by have := B.b; rwa [DerivedArrowOver.id_comp] at this
  refine ⟨L₁, L₃, T', φ₁, φ₃, ⟨?_, ?_, ?_⟩, p1, p3⟩
  · rw [ba, ← DerivedArrowOver.comp_assoc φ e T₀.a (ef := f) (fg := 𝟙 Y) (efg := f) (a := 0) (b := 0) (c := 0)
      (by simp) (by simp) (by simp) (by omega) (by omega) (by omega), hφe]
    exact A.a
  · apply (he.bij f f (by simp) 0 0 (by omega) K₃).1
    show (T.b.comp φ f 0).comp e f 0 = (φ₃.comp T'.b f 0).comp e f 0
    rw [DerivedArrowOver.comp_assoc T.b φ e (ef := f) (fg := f) (efg := f) (a := 0) (b := 0) (c := 0)
      (by simp) (by simp) (by simp) (by omega) (by omega) (by omega), hφe,
      DerivedArrowOver.comp_assoc φ₃ T'.b e (ef := f) (fg := 𝟙 Y) (efg := f) (a := 0) (b := 0) (c := 0)
      (by simp) (by simp) (by simp) (by omega) (by omega) (by omega), bb]
    exact A.b
  · rw [bc]
    exact A.c
section bc
variable {X' S' S : SmallScheme₂} {p : X ⟶ S} {p' : X' ⟶ S'} {g' : X' ⟶ X} {g : S' ⟶ S}
theorem isBC_square_comm {KA KB : D Λ X} {LA LB : D Λ S} {KA' KB' : D Λ X'} {LA' LB' : D Λ S'} {m : ℤ}
    {θ' : DerivedArrowOver p' 0 KA' LA'} {θ : DerivedArrowOver p 0 KA LA} {ψA : DerivedArrowOver g' 0 KA' KA} {χA : DerivedArrowOver g 0 LA' LA}
    {φ' : DerivedArrowOver p' 0 KB' LB'} {φ : DerivedArrowOver p 0 KB LB} {ψB : DerivedArrowOver g' 0 KB' KB} {χB : DerivedArrowOver g 0 LB' LB}
    (hA : IsBC θ' θ ψA χA) (hB : IsBC φ' φ ψB χB)
    (α : DerivedArrowOver (𝟙 X) m KA KB) (α' : DerivedArrowOver (𝟙 X') m KA' KB') (β : DerivedArrowOver (𝟙 S) m LA LB) (β' : DerivedArrowOver (𝟙 S') m LA' LB')
    (h1 : α'.comp ψB g' m = ψA.comp α g' m) (h2 : β'.comp χB g m = χA.comp β g m)
    (top : α.comp φ p m = θ.comp β p m) : α'.comp φ' p' m = θ'.comp β' p' m := by
  have hw := hA.sq.w
  apply (hB.c₂.bij p' (g' ≫ p) hw.symm m m (by omega) KA').1
  show (α'.comp φ' p' m).comp χB (g' ≫ p) m hw.symm = (θ'.comp β' p' m).comp χB (g' ≫ p) m hw.symm
  rw [DerivedArrowOver.comp_assoc α' φ' χB (ef := p') (fg := g' ≫ p) (efg := g' ≫ p) (a := m) (b := 0) (c := m)
      (by simp) hw.symm hw.symm (by omega) (by omega) (by omega), hB.w,
    ← DerivedArrowOver.comp_assoc α' ψB φ (ef := g') (fg := g' ≫ p) (efg := g' ≫ p) (a := m) (b := 0) (c := m)
      (by simp) rfl rfl (by omega) (by omega) (by omega), h1,
    DerivedArrowOver.comp_assoc ψA α φ (ef := g') (fg := p) (efg := g' ≫ p) (a := m) (b := m) (c := m)
      (by simp) (by simp) rfl (by omega) (by omega) (by omega), top,
    ← DerivedArrowOver.comp_assoc ψA θ β (ef := g' ≫ p) (fg := p) (efg := g' ≫ p) (a := 0) (b := m) (c := m)
      rfl (by simp) (by simp) (by omega) (by omega) (by omega), ← hA.w,
    DerivedArrowOver.comp_assoc θ' χA β (ef := g' ≫ p) (fg := g) (efg := g' ≫ p) (a := 0) (b := m) (c := m)
      hw.symm (by simp) (by simp) (by omega) (by omega) (by omega), ← h2,
    DerivedArrowOver.comp_assoc θ' β' χB (ef := p') (fg := g) (efg := g' ≫ p) (a := m) (b := m) (c := m)
      (by simp) (by simp) hw.symm (by omega) (by omega) (by omega)]
end bc
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem good_of_acycOn3e {T T' A A' : SmallScheme₂} {f : T' ⟶ T} {n : ℤ} {K' : D Λ T'} {K : D Λ T} (φ : DerivedArrowOver f n K' K)
    {j : A ⟶ T} [IsOpenImmersion j] {j' : A' ⟶ T'} {fa : A' ⟶ A} (sq : IsPullback j' fa f j) {J : D Λ T}
    {ψ : DerivedArrowOver j 0 (done Λ A) J} (hψ : ψ.IsExt0) (H : φ.AcycOn j j' fa sq.w) : Good3e φ J := by
  intro m k hk
  obtain ⟨φ', hφ'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree j K).bij fa (j' ≫ f) sq.w.symm n n (add_zero n) _).2
    ((DerivedArrowOver.cartesianArrow j' K').comp φ (j' ≫ f) n)
  beta_reduce at hφ'
  have ac := (acyc_iff_bijective_comp φ').1 (H φ' hφ') m k hk
  have hP := hψ.bijective_cartesian_comp_of_ext0 (show IsPullback j (𝟙 A) (𝟙 T) j from IsPullback.of_vert_isIso ⟨by simp⟩) (DerivedArrowOver.cartesianArrow j K)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) m j (by simp)
  have hQ := hψ.bijective_cartesian_comp_of_ext0 sq (DerivedArrowOver.cartesianArrow j' K') (DerivedArrowOver.cart_isCartesianOfDegree _ _) k (j' ≫ f) rfl
  have hS₁ := hψ.1.bij (𝟙 A) j (by simp) m m (add_zero m) ((derivedEtalePullback Λ j).obj K)
  have hS₂ := hψ.1.bij fa (j' ≫ f) sq.w.symm k k (add_zero k) ((derivedEtalePullback Λ j').obj K')
  have hR : Function.Bijective (fun w : DerivedArrowOver j m ((derivedEtalePullback Λ j).obj K) J => φ'.comp w (j' ≫ f) k sq.w.symm hk) := by
    have e : (fun w : DerivedArrowOver j m ((derivedEtalePullback Λ j).obj K) J => φ'.comp w (j' ≫ f) k sq.w.symm hk) ∘
        (fun y : EtaleHypercohomology ((derivedEtalePullback Λ j).obj K) m => y.comp ψ j m (by simp) (add_zero m)) =
        (fun y : DerivedArrowOver fa k ((derivedEtalePullback Λ j').obj K') (done Λ A) => y.comp ψ (j' ≫ f) k sq.w.symm (add_zero k)) ∘
        (fun y => φ'.comp y fa k (by simp) hk) :=
      funext fun y => (DerivedArrowOver.comp_assoc φ' y ψ (ef := fa) (fg := j) (by simp) (by simp) sq.w.symm hk (add_zero m)
        (add_zero k)).symm
    exact (Function.Bijective.of_comp_iff _ hS₁).1 (by rw [e]; exact hS₂.comp ac)
  have e2 : (fun z : DerivedArrowOver f k K' J => (DerivedArrowOver.cartesianArrow j' K').comp z (j' ≫ f) k rfl (zero_add k)) ∘ (compArrowAddHom φ J m k hk) =
      (fun w : DerivedArrowOver j m ((derivedEtalePullback Λ j).obj K) J => φ'.comp w (j' ≫ f) k sq.w.symm hk) ∘
      (fun x : DerivedArrowOver (𝟙 T) m K J => (DerivedArrowOver.cartesianArrow j K).comp x j m (by simp) (zero_add m)) := by
    funext x
    show (DerivedArrowOver.cartesianArrow j' K').comp (φ.comp x f k (by simp) hk) (j' ≫ f) k rfl (zero_add k) =
      φ'.comp ((DerivedArrowOver.cartesianArrow j K).comp x j m (by simp) (zero_add m)) (j' ≫ f) k sq.w.symm hk
    rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow j' K') φ x (ef := j' ≫ f) (fg := f) rfl (by simp) (by simp) (zero_add n) hk hk,
      ← hφ', DerivedArrowOver.comp_assoc φ' (DerivedArrowOver.cartesianArrow j K) x (fg := j) sq.w.symm (by simp) (by simp) (add_zero n) (zero_add m) hk]
  exact (Function.Bijective.of_comp_iff' hQ _).1 (by rw [e2]; exact hR.comp hP)

theorem acyc_of_mayerVietoris {T U V W T' U' V' W' : SmallScheme₂} {u : U ⟶ T} {v : V ⟶ T} {a : W ⟶ U} {b : W ⟶ V} (h : MayerVietorisSquare₂ u v a b)
    {f : T' ⟶ T} {u' : U' ⟶ T'} {v' : V' ⟶ T'} {w' : W' ⟶ T'} {fu : U' ⟶ U} {fv : V' ⟶ V} {fw : W' ⟶ W}
    (hu : IsPullback u' fu f u) (hv : IsPullback v' fv f v) (hw : IsPullback w' fw f (a ≫ u))
    {n : ℤ} {K' : D Λ T'} {K : D Λ T} (φ : DerivedArrowOver f n K' K) (hK' : Bdd K') (hK : Bdd K)
    (Hu : φ.AcycOn u u' fu hu.w) (Hv : φ.AcycOn v v' fv hv.w) (Hw : φ.AcycOn (a ≫ u) w' fw hw.w) : φ.Acyc := by
  haveI := h.ou; haveI := h.ov; haveI := mayerVietorisSquare_isOpenImmersion h
  obtain ⟨d⟩ := nonempty_mayerVietorisConeData Λ h
  have gu := good_of_acycOn3e φ hu d.eu Hu
  have gv := good_of_acycOn3e φ hv d.ev Hv
  have gw := good_of_acycOn3e φ hw d.ew Hw
  have g1 := five₃3e φ d.T₁ gw gu
  have g2 := good_of_isCartesianOfDegree φ d.c₃ g1
  have g3 := five₂3e φ d.T₂ gv g2
  exact (acyc_iff_bijective_comp φ).2 g3
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace SheafMapCohomologyBijective
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

abbrev shAct {F G : Sh Λ X} (a : F ⟶ G) (m : ℤ) : EtaleHypercohomology ((singleTerm₂ Λ X).obj F) m →ₗ[Λ] EtaleHypercohomology ((singleTerm₂ Λ X).obj G) m :=
  (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a)).actLinearMap m m

theorem shAct_comp {F G H : Sh Λ X} (a : F ⟶ G) (b : G ⟶ H) (m : ℤ) (c : EtaleHypercohomology ((singleTerm₂ Λ X).obj F) m) :
    shAct b m (shAct a m c) = shAct (a ≫ b) m c := by
  show DerivedArrowOver.act _ (DerivedArrowOver.act _ c m) m = DerivedArrowOver.act _ c m
  rw [DerivedArrowOver.act_act _ _ c (Category.id_comp _) (by omega) (by omega) (zero_add 0), DerivedArrowOver.ofD₀_comp, Functor.map_comp]

theorem zero_act_eq_zero₃ {m n k : ℤ} {K L : D Λ X} (c : EtaleHypercohomology L n) (h : m + n = k) : (0 : DerivedArrowOver (𝟙 X) m K L).act c k = 0 := by
  rw [DerivedArrowOver.act_id_map _ _ h, DerivedArrowOver.zero_comp]

section tri
variable {K₁ K₂ K₃ : D Λ X} (R : Tri K₁ K₂ K₃)

theorem ba (m : ℤ) (y : EtaleHypercohomology K₁ m) : R.b.act (R.a.act y m) m = 0 := by
  rw [DerivedArrowOver.act_act _ _ y (Category.id_comp _) (by omega) (by omega) (zero_add 0), R.b_a, zero_act_eq_zero₃]

theorem ac (m k : ℤ) (hk : 1 + m = k) (y : EtaleHypercohomology K₃ m) : R.a.act (R.c.act y k) k = 0 := by
  rw [DerivedArrowOver.act_act _ _ y (Category.id_comp _) hk (by omega) (zero_add 1), R.a_c, zero_act_eq_zero₃]

theorem cb (m k : ℤ) (hk : 1 + m = k) (y : EtaleHypercohomology K₂ m) : R.c.act (R.b.act y m) k = 0 := by
  rw [DerivedArrowOver.act_act _ _ y (Category.id_comp _) (by omega) (by omega) (add_zero 1), R.c_b, zero_act_eq_zero₃]

theorem exA (m k : ℤ) (hk : 1 + m = k) (x : EtaleHypercohomology K₁ k) (h : R.a.act x k = 0) : ∃ y : EtaleHypercohomology K₃ m, R.c.act y k = x := by
  rw [DerivedArrowOver.act_id_map _ _ (by omega)] at h
  obtain ⟨y, hy⟩ := R.ex₁ m k hk _ x h
  exact ⟨y, by rw [DerivedArrowOver.act_id_map _ _ hk]; exact hy⟩

theorem exB (m : ℤ) (x : EtaleHypercohomology K₂ m) (h : R.b.act x m = 0) : ∃ y : EtaleHypercohomology K₁ m, R.a.act y m = x := by
  rw [DerivedArrowOver.act_id_map _ _ (by omega)] at h
  obtain ⟨y, hy⟩ := R.ex₂ m _ x h
  exact ⟨y, by rw [DerivedArrowOver.act_id_map _ _ (by omega)]; exact hy⟩

theorem exC (m k : ℤ) (hk : 1 + m = k) (x : EtaleHypercohomology K₃ m) (h : R.c.act x k = 0) : ∃ y : EtaleHypercohomology K₂ m, R.b.act y m = x := by
  rw [DerivedArrowOver.act_id_map _ _ hk] at h
  obtain ⟨y, hy⟩ := R.ex₃ m k hk _ x h
  exact ⟨y, by rw [DerivedArrowOver.act_id_map _ _ (by omega)]; exact hy⟩

theorem c_inj (m k : ℤ) (hk : 1 + m = k) (h : Subsingleton (EtaleHypercohomology K₂ m)) : Function.Injective (R.c.actLinearMap m k hk) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  obtain ⟨z, hz⟩ := exC R m k hk y hy
  rw [← hz, Subsingleton.elim z 0]
  exact (R.b.actLinearMap m m).map_zero

theorem c_surj (m k : ℤ) (hk : 1 + m = k) (h : Subsingleton (EtaleHypercohomology K₂ k)) : Function.Surjective (R.c.actLinearMap m k hk) :=
  fun x => exA R m k hk x (Subsingleton.elim _ _)

theorem b_surj (m k : ℤ) (hk : 1 + m = k) (h : Subsingleton (EtaleHypercohomology K₁ k)) : Function.Surjective (R.b.actLinearMap m m) :=
  fun x => exC R m k hk x (Subsingleton.elim _ _)

theorem a_bij (k m : ℤ) (hk : 1 + k = m) (h₁ : Subsingleton (EtaleHypercohomology K₃ k)) (h₂ : Subsingleton (EtaleHypercohomology K₃ m)) :
    Function.Bijective (R.a.actLinearMap m m) := by
  refine ⟨?_, fun x => exB R m x (Subsingleton.elim _ _)⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨y, hy⟩ := exA R k m hk x hx
  rw [← hy, Subsingleton.elim y 0]
  exact (R.c.actLinearMap k m hk).map_zero

end tri

theorem shAct_bij (hCP : VanishingOfZeroAtClosedPoints Λ) {T : Type} [TopologicalSpace T] [CHaus T] {F G : Sh Λ (SpecContinuousFunctions T)} (a : F ⟶ G)
    [Mono a] (h : ∀ t : T, Epi ((pb Λ (evalPoint t)).map a)) (m : ℤ) : Function.Bijective (shAct a m) := by
  have hS : (ShortComplex.mk a (cokernel.π a) (cokernel.condition a)).ShortExact :=
    { exact := ShortComplex.exact_cokernel a }
  have van : ∀ k, Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj (cokernel a)) k) := by
    refine hCP T _ (bounded_single₂ _) fun t => ?_
    have hS' := hS.map_of_exact (pb Λ (evalPoint t))
    have := h t
    have hz : (pb Λ (evalPoint t)).map (cokernel.π a) = 0 := by
      rw [← cancel_epi ((pb Λ (evalPoint t)).map a), ← Functor.map_comp, cokernel.condition, Functor.map_zero, comp_zero]
    have : Epi ((pb Λ (evalPoint t)).map (cokernel.π a)) := hS'.epi_g
    exact ((singleTerm₂ Λ _).map_isZero (IsZero.of_epi_eq_zero _ hz)).of_iso
      (((pb Λ (evalPoint t)).mapDerivedCategorySingleFunctor 0).app _)
  exact a_bij (Tri.ofSES hS) (m - 1) m (by omega) (van _) (van _)

end SheafMapCohomologyBijective
end UniformisedCohomology
end
end
