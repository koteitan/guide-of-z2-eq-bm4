[English](README.md) | [Japanese](README-ja.md)

# ‖PA‖ ≤ ‖PrSS‖ の Lean による形式化

このディレクトリは、[`..`](..) の資料の証明を Lean 4 で形式化する。上流のプロジェクト [z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4)（リビジョン `9bd7bb0`）の定義とコンパイラを使う。

## 主定理

```lean
theorem PaLeqPrss.OneSorted.pa_le_prss_unconditional :
    ordinal ≤ PaLeqPrss.PrSS.ordinal
```

- `ordinal` は $`\|\mathrm{PA}\|`$ である（第 2 章の定義 8）。`PaLeqPrss.PrSS.ordinal` は $`\|\mathrm{PrSS}\|`$ である（第 1 章の定義 8）。
- この定理は仮定を持たない。`pa_le_prss` に `assumption1` を適用したものである。

```lean
theorem PaLeqPrss.OneSorted.pa_le_prss
    (assumption : ∀ p : Presentation, ∃ h, Machine.Assumption1 (Machine.initial p.program) h) :
    ordinal ≤ PaLeqPrss.PrSS.ordinal

theorem PaLeqPrss.OneSorted.assumption1 (p : Presentation) :
    ∃ h, Machine.Assumption1 (Machine.initial p.program) h
```

- `Presentation` は PA の提示 $`(\varphi, D)`$ である（第 2 章の定義 7）。$`D`$ は PA での $`\mathrm{Min}(\varphi)`$ の導出である。
- `p.program` はプログラム $`c_D`$ である（第 4 章の定義 9）。`Machine.initial p.program` は初めの局面 $`K_0 = \langle c_D, [\,] \rangle`$ である。
- `Machine.Assumption1 K₀ h` は、数 $`h`$ についての第 5 章の命題 1 である。Lean の名前は、前の呼び名「仮定 1」のままにしてある。
- `pa_le_prss` は第 3 章から第 5 章の議論である。すべての提示についての命題 1 から、主定理を出す。
- `assumption1` は第 6 章の定理 3 である。その証明は $`h = V + 3`$ をとる。$`V`$ は `p.cap` である。

これらの定理は標準の公理だけに依存する。

```
'PaLeqPrss.OneSorted.pa_le_prss_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaLeqPrss.OneSorted.assumption1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## ファイル

| ファイル | 内容 | 資料の命題 |
|---|---|---|
| `PaLeqPrss/PrSS.lean` | 数列、展開、種、生成された数列、PrSS の関係、BM4 への写像 ι | 第 1 章: 定義 1–7、性質 1, 2 |
| `PaLeqPrss/PrSSOrdinal.lean` | BM4 を通した PrSS の整列性、‖PrSS‖ | 第 1 章: 定理 1、定義 8 |
| `PaLeqPrss/PA.lean` | PA₂（上流の 2 種類の言語の上の PA）、その健全性、その提示 | 第 2 章の性質 2 に使う |
| `PaLeqPrss/OneSorted.lean` | PA の言語、公理、導出、Min(φ)、提示、‖PA‖、comp(D)、挑戦者、$`c_D`$、命題 1 を仮定にした主定理 | 第 2 章: 定義 1–3, 6–8、性質 2。第 4 章: 定理 1、定義 8, 9。第 3 章: 定理 1, 2 |
| `PaLeqPrss/Induction.lean` | 帰納法の公理のプログラム | 第 4 章: 定理 1（帰納法） |
| `PaLeqPrss/Compile.lean` | 帰納法の実例の型とその生産者。PA₂ の $`c_D`$ | 第 4 章: 定理 1（帰納法） |
| `PaLeqPrss/Commands.lean` | `Plain`: プログラムが `call`、`alloc`、`allocBatch`、`first`、`next` だけを使う | 第 4 章: 定義 4 |
| `PaLeqPrss/Machine.lean` | 値、局面、1 歩、実行、命題 1、補題 1 | 第 4 章: 定義 5, 6。第 5 章: 定義 1、補題 1、命題 1 |
| `PaLeqPrss/Embed.lean` | 順位 $`f`$、補題 2、埋め込み | 第 5 章: 定義 2、補題 2、定理 1。第 3 章: 定理 2 |
| `PaLeqPrss/Height.lean` | 実行の木の高さによる命題 1 の言い換え | 第 5 章: 性質 1 |
| `PaLeqPrss/Plain.lean` | $`c_D`$ は `Plain` である。$`K_0`$ からの実行は `fresh`、`pack`、`unpack` に着かない | 第 4 章: 定義 4, 6 |
| `PaLeqPrss/Tower.lean` | $`\omega^\alpha`$ と塔 $`\tau`$ | 第 6 章: 定義 1、事実 1 |
| `PaLeqPrss/Cost.lean` | 評価の値、閉包、レベル $`k`$ の評価、レベル 0 の評価が 1 歩ごとに減ること | 第 6 章: 定義 2–4、補題 1、系 1 |
| `PaLeqPrss/Levels.lean` | ずれの関係、下げの関係、基本補題、代入、下げの補題、レベル $`V+1`$ の評価 | 第 6 章: 定義 5, 6、補題 2–5、系 2、定理 1 |
| `PaLeqPrss/PrSSLower.lean` | 展開の形、つなぎ、写像 sh、$`\tau(h) \le \mathrm{ord}(T_h)`$ | 第 6 章: 定義 7、補題 6–9、系 3、定理 2 |
| `PaLeqPrss/Assumption1.lean` | すべての提示についての命題 1、仮定のない主定理 | 第 6 章: 定理 3、系 4。第 3 章: 定理 1 |

主な宣言:

| 宣言 | 資料の命題 |
|---|---|
| `PaLeqPrss.PrSS.wellOrdered` | 第 1 章の定理 1 |
| `PaLeqPrss.OneSorted.Derivation` | PA の導出（2.2 節） |
| `PaLeqPrss.OneSorted.Min` | 第 2 章の定義 6 |
| `PaLeqPrss.OneSorted.compile` | comp(D)（第 4 章の定理 1） |
| `PaLeqPrss.OneSorted.link` | $`c_D`$（第 4 章の定義 9） |
| `PaLeqPrss.Machine.Step` | 第 4 章の定義 6 |
| `PaLeqPrss.Machine.Run.good` | 第 5 章の補題 1 |
| `PaLeqPrss.Machine.rank_lt` | 第 5 章の補題 2 |
| `PaLeqPrss.OneSorted.embed` | 第 3 章の定理 2 |
| `PaLeqPrss.Machine.property1` | 第 5 章の性質 1 |
| `PaLeqPrss.OneSorted.supported` | `fresh`、`pack`、`unpack` の 1 歩は起きない |
| `PaLeqPrss.Cost.step_lt` | 第 6 章の補題 1 |
| `PaLeqPrss.Cost.ext_wf`、`PaLeqPrss.Cost.ht_le` | 第 6 章の系 1 |
| `PaLeqPrss.Cost.fundR` | 第 6 章の補題 2 |
| `PaLeqPrss.Cost.fundS` | 第 6 章の補題 4 |
| `PaLeqPrss.Cost.top_bound` | 第 6 章の補題 5 |
| `PaLeqPrss.Cost.sem_zero_lt_tower` | 第 6 章の定理 1 |
| `PaLeqPrss.PrSS.ordP_append` | 第 6 章の補題 8 |
| `PaLeqPrss.PrSS.phi_le_ordP_E` | 第 6 章の補題 9 |
| `PaLeqPrss.PrSS.tower_le_ordP_seed` | 第 6 章の定理 2 |
| `PaLeqPrss.OneSorted.assumption1` | 第 6 章の定理 3 |
| `PaLeqPrss.OneSorted.pa_le_prss` | 第 3 章の定理 1（命題 1 を仮定にした形） |
| `PaLeqPrss.OneSorted.pa_le_prss_unconditional` | 第 3 章の定理 1 |

## 資料の書き表し方

1. **PA の言語。** 数の変数 $`\vec n`$ を持つ PA の論理式を、自由変数の文脈 $`(\vec n, X)`$ の上流の論理式で表す。$`X`$ は集合の変数である。原子論理式 $`t \in P`$ は $`t \in X`$ である。量化子と等号はすべて数についてのものである（`PAFormula`）。上流の言語の関係記号は $`\in`$ の 1 つだけである。関数記号の値はすべて数である。よって、これらの論理式は PA の論理式とちょうど一致する。
2. **導出。** 規則は上流の規則である。論理公理、三段論法、汎化、強め、代入である。論理公理は PA の論理式でなければならない。汎化と強めは数の変数に作用する。代入は $`X`$ を変えない。よって、どの規則も $`P`$ を束縛せず、置き換えない。
3. **第 2 章の性質 2。** PA の導出は PA₂ の導出に移る（`Derivation.toPA2`）。上流の健全性定理から、$`\prec_\varphi`$ は整列順序である。標準モデル $`\mathbb N_Y`$ 以外の PA のモデルは定義しない。
4. **comp(D)。** 三段論法、汎化、代入、強め、論理公理、公理 1〜7 には上流のプログラムを使う。帰納法の公理のプログラムは `Induction.lean` である。このプログラムは階数 $`\mathrm{rk}(\theta)`$ の $`[\![\theta(i)]\!]`$ の値を渡す。強めでは、上流のプログラムが `Classical.choice` で数を選ぶ。
5. **挑戦者。** 挑戦者は、第 4 章の定義 8 の手順 1〜3 の上流のプログラムである。$`\mu`$ を $`X = P`$ で特殊化する段はない。
6. **命令。** 上流のプログラムの型には、命令 `fresh`、`pack`、`unpack` もある。`Machine.lean` では、これらの命令を持つ局面は 1 歩で自分自身に移る。`Plain.lean` は次を証明する。$`c_D`$ はこれらの命令を持たない。$`K_0`$ からの実行はこれらの命令に着かない。よって、$`K_0`$ からの実行は第 4 章の定義 6 の実行である。
7. **命題 1。** `Machine.Ranking` は第 5 章の命題 1 のデータである。写像 $`\mathrm{arr}`$、条件 $`\mathrm{arr}(\rho_0) \lt T_h`$、すべての 1 歩での減少である。`Machine.Assumption1` は、このデータが存在することを表す。
8. **評価。** `Cost.lean` の `Sem t` は、第 6 章の定義 2 の集合 $`\mathcal S(t)`$ である。`height` は重み、`apply` は働きである。`sem k`、`valSem k`、`semK k` は、それぞれプログラムの $`\mathrm{ev}_k`$、$`\mathrm{val}_k`$、局面の $`\mathrm{ev}_k`$ である。
9. **ω の冪。** `Tower.lean` は $`\omega^\alpha`$ を `phi` として、第 6 章の事実 1 の式 $`\max(1, \sup_{\beta \lt \alpha} \omega^\beta \cdot \omega)`$ で定義する。Mathlib の順序数の冪は使わない。`tower h` は $`\tau(h)`$ である。`PrSSLower.lean` では、第 6 章の定義 7 の写像 sh を `E` と書く。

## 形式化していないこと

- 第 5 章の 5.4 節（本編の方法では命題 1 が得られない理由）。
- $`\|\mathrm{PA}\| = \varepsilon_0`$。資料もこれを使わない。

## ビルド

ツールチェインは `lean-toolchain` にある（Lean `v4.33.0-rc1`）。上流のプロジェクトは `lakefile.toml` で固定している。

```
lake exe cache get
lake build
```
