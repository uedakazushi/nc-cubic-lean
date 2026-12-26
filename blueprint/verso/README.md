# Verso Blueprint

2026-12-27 / v1.0.0

`poisson-cubic` A-v66 の本文と付録の数学的な設計を、公式
[VersoBlueprint](https://github.com/leanprover/verso-blueprint) の **v4.35.0** で記述する。
Lean 4.35.0を使う独立したLake packageであり、本文の数式、依存グラフ、進捗表、
検証済みLean宣言へのリンクをHTMLに、印刷用の静的版をLuaLaTeXでPDFに生成する。
主ライブラリの依存pinは変更しない。`packagesDir = "../../.lake/packages"` により
ルートと依存チェックアウト・コンパイル結果を共有する（独立したローカルビルド成果物と
HTML・PDF 出力は引き続き独立）。

## 本文

| ファイル | 担当する課題 |
|---|---|
| [Blueprint.lean](NcCubicBlueprint/Blueprint.lean) | 古典論全体の目標、分類の証明、実装順、検証の読み方 |
| [Foundations.lean](NcCubicBlueprint/Chapters/Foundations.lean) | P0–P6b：多項式・Hessian・Jacobi・ブロックの逆構成 |
| [LieTheory.lean](NcCubicBlueprint/Chapters/LieTheory.lean) | L0–L5：非退化形式、support、Lie理論の証拠、三次元分解 |
| [Completion.lean](NcCubicBlueprint/Chapters/Completion.lean) | A・G0–G2・T：アフィン分類、表示・持上げ・降下、幾何学的分類 |
| [Classical.lean](NcCubicBlueprint/Chapters/Classical.lean) | 一般階数、葉と退化、Bondal 下界、モジュライ、特殊ブロック、付録 |

分類の参照版の定理1.1(3)に対応する19課題は証明済みである。
A は `NcCubic.theorem113_affine`、T は `NcCubic.theorem113` が証明する。
`Classical.lean` では [A-v66](../../paper/poisson-cubic.json) の各結論について課題を追跡する。
分類の証明から一般階数の証明までの差は [Blueprint の概要](../README.md) に記す。
各章の証明設計と検証済みの Lean 宣言を区別する。以下は分類で使う宣言の例である。

- P1 → `NcCubic.CubicDifferential.hessian_gradient`：微分の次数・Euler・Hessian恒等式と線形性。
- L0 → `NcCubic.NondegenerateForm.exists_nondegenerate`：無限体上の基点自由な対称形式族に非退化元が存在する。
- P4 → `NcCubic.CubicDifferential.hessian_basepoint_free`：孤立gradient条件からの基点自由性。
- P6a → `NcCubic.Jacobian.jacobi`：一ブロックのJacobian括弧。関連する9定理を検証済み。
- L2 → `NcCubic.LieObstruction.no_highest_root_witness`：明示された証拠からの矛盾。
  根基型・最高根型・交差括弧に関する計5定理を検証済み。証拠の存在は含めない。

代表宣言との関連付けだけで課題全体を完了とはしない。

## 生成と検査

新章の型と記法だけを確かめるには、固定依存を用意してこのディレクトリで
`lake build NcCubicBlueprint.Chapters.Classical` を実行する。
この検査では旧分類の再ビルド、全章を結合した依存グラフの描画や PDF 出力は行わない。

初回にLeanと主ライブラリを準備する場合は、リポジトリのルートで次を実行する。

```bash
bash scripts/bootstrap.sh
```

本文の生成はルートから次のコマンドで行う。

```bash
bash scripts/build_blueprint.sh
```

生成先はHTMLが `blueprint/verso/_out/site/html-multi/index.html`、
PDFが `blueprint/verso/_out/site/pdf/main.pdf`、生成TeXが
`blueprint/verso/_out/site/tex/main.tex` である。
HTMLには数式のある章、対話的な依存グラフ、進捗表とリンクを生成する。
PDFにはVersoの静的TeXレンダリングを用い、対話的機能は含めない。

PDFのビルドには `lualatex`、`kpsewhich`、`luatexja.sty` と
Versoが要求するTeX Liveパッケージ・Source系フォントパッケージが必要である。
Macでは日本語対応を含むMacTeXを推奨する。`scripts/blueprint_lualatex.sh` は
生成TeXのプリアンブルに `\\usepackage{luatexja}` を一度だけ挿入して
日本語を組版する。原稿ソースやHTML用KaTeXのマクロには変更を加えない。
各章に固有の参照名と英字の出力パスを指定し、日本語見出しからのURL衝突を避ける。
生成前にこのHTMLディレクトリを置換し、改名前の章を残さない。
全体ビルド・公理監査を含めて検証するときはルートで `lake build`。
分類は `bash scripts/check.sh --normal-form`、全体の完成は `bash scripts/check.sh --complete`
で確認する。後者は未完の間は非ゼロで終了する。実行結果は [STATUS](../../docs/STATUS.md)、
環境に固有の TeX 補完手順は [TEX_RUNTIME](../../docs/TEX_RUNTIME.md) を参照する。
主原稿の組版は別途ルートで `latexmk papers/nc-cubic-lean.tex` を実行する。

初回はVersoBlueprint・Versoと補助依存の取得にネットワーク接続が必要。
この独立した Lake package でも Stacks の Git partial clone が失敗し得るため、
`scripts/build_blueprint.sh` はルート共通の `scripts/resolve_deps.sh` を呼ぶ。
旧 `blueprint/verso/.lake/packages` が残っている場合は再利用されない。
必要なら、ビルドが停止している状態でルートから
`python3 scripts/reuse_legacy_builds.py --apply` を実行し、既存の成果物を移行する。
Stacks の HTTP 400 / promisor remote エラー時には、固定SHAのフィルターなしfetchで
一度修復して依存解決を再試行する。手動で復旧する場合はリポジトリルートから
`bash scripts/resolve_deps.sh blueprint/verso` とする。
manifestが存在しない場合は依存の無断更新を避けるため停止する。
固定した `lake-manifest.json` と、ルートと共有する9依存のpinを保持する。
クリーンな新規cloneでの全依存再取得は未検証である。
GitHub ActionsやGitHub Pagesへの公開は設定していない。

## 同期の規則

[../tasks.json](../tasks.json) がラベル・依存関係・受入条件・状態の正本である。
本文の `(uses := "...")` と同時に更新し、ルートで
`python3 scripts/check_blueprint.py` を実行する。固定した原典のファイルがある場合は
`python3 scripts/check_blueprint.py --source ../poisson-cubic` でハッシュと網羅性を照合する。
原典の位置は `source`、実装先候補は `planned_module` に置く。
これらの候補は存在するファイル・宣言を保証するものではない。

補題ディレクティブは固定版APIの `:::lemma_`、数式はVersoのmath記法を使う。
本文中のLean宣言名はバッククォートで囲む。章内の最初の見出しは `#` とする。
未証明の設計に `:::proof` やLean関連付けを追加して、完了状態を作らない。
将来Lean側で属性を付ける方式へ移す場合も、文書だけのために主packageへ
Verso依存を追加しない。

上流の仕様は
[Getting started](https://github.com/leanprover/verso-blueprint/blob/v4.35.0/doc/GETTING_STARTED.md) と
[Manual](https://github.com/leanprover/verso-blueprint/blob/v4.35.0/doc/MANUAL.md) を参照する。
