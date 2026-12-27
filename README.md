# nc-cubic-lean

**共同研究：** 本リポジトリは大川新之介・植田一石の共同研究プロジェクトです。この表示は個々の論文の著者を確定するものではありません。

2026-12-27 / v1.36.0

**滑らかな複素三次超曲面の Poisson 構造を扱う古典論文の中心結果を Lean で形式化しました。**

対象は [poisson-cubic の A-v66](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/poisson-cubic.tex)
です。[原典の固定情報](paper/poisson-cubic.json) に従い、本文と付録にある定理7件、命題15件、補題12件、系3件、例2件の全39項目を証明しました。分類と補助課題を合わせた[台帳](blueprint/tasks.json)の64課題すべてに Lean の証明があります。

**証明済みの出発点** は、非零 Poisson 構造の三変数 Jacobian ブロックへの分解と逆構成です。
[分類の参照版](paper/cubic_poisson_paper_20261104.pdf) の定理1.1(3)に対応します。
[ブロックごとの階数計算](NcCubic/PaperBlockRank.lean)では、共通中心がない場合も含め、
錐・Euler 商・その接超平面で階数が同時に $2k$ となる稠密開集合を Lean で構成しました。
さらに[標準表示からの階数定理](NcCubic/NormalRank.lean)では、元の座標の各チャートで
実際の正則関数の括弧を評価してこの階数を得ました。
[A-v66 の正規形定理](NcCubic/PaperNormal.lean)ではこの計算を分類の両方向に適用し、
与えられた切断と射影空間への一意延長で一般階数がともに $2k$ になることを証明しました。
[ブロックの内在的復元](NcCubic/PaperBlocks.lean)は縮約の外積平方のイデアル、
被約性、極小素イデアルに加え、[各成分の座標環と空の直和の場合](NcCubic/PaperBlocksCoordinates.lean)も検証しました。
[任意の切断の表示と一意な延長](NcCubic/PaperRepresentation.lean)、
[全退化スキームのイデアル層](NcCubic/PaperIdeal.lean)、
[元の閉埋め込みでのイデアル層の比較](NcCubic/PaperBondalComparison.lean)、
[与えられた切断に対する全階数の Bondal 下界と既約成分の存在](NcCubic/PaperBondal.lean)、
[退化台と零点の余積分解](NcCubic/PaperSupport.lean)、[元の切断からの構成](NcCubic/PaperSupportOriginal.lean)と[ブロックからの逆構成](NcCubic/PaperDegeneracyCanonical.lean)、
[非零 Poisson 切断からの第一積分の構成](NcCubic/PaperFibresNormal.lean)、[第一積分の微分](NcCubic/PaperFibres.lean)、[重み付き射影スキームへの優越的有理写像](NcCubic/PaperFibresRational.lean)、
[中心変数がない場合の射影超平面](NcCubic/PaperFibresOrdinaryGeometry.lean)、[解析的な葉](NcCubic/PaperIntegrals.lean)と[一般葉の閉包](NcCubic/PaperClosure.lean)、[飽和後の成分の選択](NcCubic/PaperFamilyResidualSelection.lean)と[残余二次曲面](NcCubic/PaperFamilyResidual.lean)、
[Fermat 三様体](NcCubic/PaperThreefold.lean)と[分離型四様体](NcCubic/PaperElliptic.lean)、[元の切断と退化因子・零点](NcCubic/PaperEllipticOriginalData.lean)、[特異スキームの横断長](NcCubic/PaperSplitSingular.lean)、
[階数2のパラメータ空間と一般の三次超曲面](NcCubic/PaperGeneric.lean)、
[高次消失を保つ持上げ](NcCubic/PaperLifting.lean)と[二曲線での非零障害](NcCubic/PaperObstruction.lean)、
[完全交叉上の微分形式の消滅](NcCubic/PaperVanishing.lean)と[Poisson 構造の存在判定](NcCubic/PaperCI.lean)、
[射影斉次多様体の存在定理](NcCubic/PaperHomogeneous.lean)、
[トーリック多様体上の Poisson 括弧](NcCubic/PaperToric.lean)、
[Hessian の平面判定](NcCubic/PaperHessian.lean)と[自己共役行列での判定](NcCubic/HessianRankTest.lean)、
[残余零点の完全交叉](NcCubic/PaperZeroCI.lean)、
[任意の底変換と相対 Jacobi 方程式](NcCubic/PaperFamily.lean)、
[可約な Hessian を持つ反例](NcCubic/PaperReducible.lean)、
[固定 Fermat スキームの成分](NcCubic/PaperFermatScheme.lean)、
[最高外積の対数表示](NcCubic/PaperLog.lean)、[捻った大域切断](NcCubic/PaperLogSections.lean)と[超曲面への引き戻し](NcCubic/PaperLogSectionsPullback.lean)、
[臨界被覆と部分交叉](NcCubic/PaperCover.lean)、
[節点型・尖点型の固定成分](NcCubic/PaperNonelliptic.lean)、
[斉次 Casimir と不変超平面](NcCubic/PaperCasimir.lean)、
[平面制限が零の例](NcCubic/PaperZeroBlock.lean)、
[Fermat 型の横断長](NcCubic/PaperThickening.lean)、
[節点型と尖点型の符号付き小行列式](NcCubic/PaperMinor.lean)も Lean で証明しました。

商スタックについては[超曲面の自己同型の線形化](NcCubic/Polar.lean)、
[自己同型群関手の有限エタール性](NcCubic/PaperAutRepresented.lean)、
[群作用と押し出しの一致](NcCubic/PaperAutGlobal.lean)、
[相対族の座標変換群](NcCubic/PaperRelativeSchemeSmooth.lean)、
[対の複素点の間の Poisson 同型](NcCubic/PaperRelativeIsoPairs.lean)、
[族の同型の局所線形化](NcCubic/PaperRelativeLinear.lean)、[任意の複素代数上の対の矢](NcCubic/PolarSpreadGlobal.lean)、
[アフィンな fppf 被覆上の表示](NcCubic/PaperRelativeLocalFrames.lean)と[忘却射による同型の対応](NcCubic/PaperRelativeSiteForget.lean)、
[代表を選んだ商と射影線形群の商との同値](NcCubic/PaperRelativePGLStacks.lean)、
[相対商の成分と零構造の補集合](NcCubic/PaperStackRelativePoints.lean)を検証しました。
[忘却射の二つの 2-ファイバー](NcCubic/PolarRelativeStack.lean)も同定しました。指定した点上では Poisson スキーム、残余 gerbe 上では自己同型群による固定商が得られます。
[商スタックの点空間](NcCubic/StackQuotientHomeo.lean)を軌道空間と同定し、[固定 Fermat 商](NcCubic/PaperFermatStack.lean)の成分を整数分割で分類しました。零構造を除いてもこの分類は保たれます。[相対商の成分数と次元](NcCubic/PaperRelativeCount.lean)はエタール切片を構成して証明しました。一般階数 $2k$ ごとに1成分があり、成分数は零構造を除く前後とも $\lfloor N/3\rfloor$ です。

[集合分割の指数型母関数](NcCubic/PaperFermatEGF.lean)、[三次四様体の成分の比較](NcCubic/PaperFermatSixStacks.lean)、[原典の表の全8行](NcCubic/PaperFermatTable.lean)も検証しました。[固定商の成分から相対商の成分への全射](NcCubic/PaperFermatFibre.lean)は、整数分割の部分数を取る写像です。[一般三次](NcCubic/PaperFixedGeneric.lean)では固定スキームと固定商はともに既約です。一般階数の証明に関して、Euler 方向が像の外にある条件の開性に必要な仮定を明記し、[仮定を外したときの反例](NcCubic/GenericRankExample.lean)を追加しました。

[固定商の命題](NcCubic/PaperFixed.lean)と[相対商の定理](NcCubic/PaperRelative.lean)で、両商が有限型 Deligne–Mumford スタックであることを証明しました。相対商から滑らかな三次超曲面のスタックへの忘却射は表現可能で、有限型アフィンです。[相対商の複素点の間のすべての矢](NcCubic/PaperRelativeArrows.lean)は、表示を取ると対応する Poisson 同型に一致し、合成と逆射を保ちます。

| 範囲 | 証明した主な結果 |
|---|---|
| 正規形と一般階数 | 直線による商での階数変化、一般階数、ブロックの復元 |
| Poisson 幾何 | Casimir と葉、退化スキーム、Bondal 下界、三次四様体と持上げ障害 |
| モジュライ | 固定・相対スタック、Fermat 型の成分、非楕円型の成分と特殊ブロック |
| 付録 | 完全交叉における存在判定、トーリック多様体・等質空間の結果 |

各項目の仮定と結論は[原典と Lean の型の照合](docs/TYPE_REVIEW.md)、
証明の依存関係は [Blueprint](blueprint/README.md)、
検証を実施した範囲と制約は [STATUS](docs/STATUS.md) を参照してください。
量子化と非可換復元を扱う別論文は対象外です。

## 最初に読むもの

1. [研究方針](docs/RESEARCH_PLAN.md)：目標、完成条件、次の課題。
2. [Blueprint](blueprint/README.md)：数学的な依存関係、原論文とLeanの対応。
3. [研究ノート](docs/RESEARCH_NOTES.md)：Bertiniを置き換える線形代数の証明など。
4. [ライブラリ調査](docs/LIBRARIES.md)：mathlib / Axiom Stacks の具体的な利用先。
5. [Codexでの開始手順](docs/CODEX.md)：環境の準備と作業の進め方。
6. [形式化の主原稿](papers/nc-cubic-lean.tex)：証明済みの結果と形式化の方法。

## 実行

Linux/macOS で Bash、Python 3.9以降、Git、curl、tar、zstd を用意します。
システムの Python 3.9/3.10 でも `lake build` の整合性検査が動作するよう、
SHA-256 はストリーミング計算を使います（Python 3.11 固有の API は不要）。

```bash
bash scripts/bootstrap.sh  # 必要な場合のみ初回環境準備
source scripts/env.sh
lake build
```

`bootstrap.sh` は固定版のLeanを取得・検証し、固定した依存関係を解決し、
必要なmathlibキャッシュを取得してビルドと公理監査を実行します。
既に同じLeanが使える環境ではその実行系を利用します。
Stacks の Git partial clone が `HTTP 400` / `promisor remote` で中断された場合は、
`scripts/resolve_deps.sh` が固定コミットを `HTTP/1.1`・`--no-filter` で取得し直して
Lake の依存解決を一度だけ再試行します。通常の成功時には余分な取得をしません。
全 workspace は `nc-cubic-lean/.lake/packages/` を共有するため、同じ
mathlib・Stacks のソースや `.olean` を重複取得・コンパイルしません。
同じ復旧処理は `integrations/stacks` および `blueprint/verso` の
独立したビルドにも適用されます。いずれも固定済みのlockfileを使い、
失敗時に限り `Stacks` の不完全なpartial cloneを修復します。
未解決の場合は失敗を報告し、既存の checkout を無断で削除しません。

Linux で多数の依存ファイルを読み込む際にエラーが出た場合は、
[Stacks の実行環境の記録](docs/STACKS_RUNTIME.md)を参照してください。

### 何を検証するか

```bash
python3 scripts/check_blueprint.py       # ローカルの課題・Verso の整合性
python3 scripts/next_task.py             # 依存関係を満たした次の課題
bash scripts/check.sh --classical-check  # A-v66 の追加分をビルドし、型と公理を検査
bash scripts/check.sh                    # 現在の Lean ライブラリと公理監査
bash scripts/check.sh --normal-form      # 参照版の定理1.1(3)に関する19課題
bash scripts/check.sh --complete         # A-v66 全体の証明・型・公理を検査
```

原典と照合するには、上記のコミットの `poisson-cubic` を隣に用意して
`python3 scripts/check_blueprint.py --source ../poisson-cubic` を実行します。
ファイルのハッシュと対象の網羅性を照合します。各 Lean 宣言の仮定・結論が原典に
対応するかを別に点検しました。`lake build` の成功だけでは全目標の達成を意味しません。

主原稿はルートで `latexmk papers/nc-cubic-lean.tex` を実行して組版します。
LuaLaTeX と日本語対応の TeX Live が必要です。PDF と SyncTeX は `build/` に生成されます。
下記の Verso Blueprint とは別の原稿です。

## 固定した基盤

| 依存 | 固定版 |
|---|---|
| Lean | `leanprover/lean4:v4.35.0` |
| mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| AxiomMath/Stacks（本体のCM/Koszul証明と独立検証） | `5ed82d14634e8d9576bb844c7bd4e3da66d450e7` |

通常の証明ライブラリはmathlibと固定版Stacksの必要モジュールに依存します。
`NcCubic/GradientRegularity.lean` がCohen–Macaulay性・局所正則列・Koszulの局所大域接続を
使い、gradientの低次数syzygy消滅を証明します。
[原点での局所化からの移行](NcCubic/PaperGradient.lean)を加え、全多項式環での正則列も証明しました。
[integrations/stacks](integrations/stacks/README.md) の独立したAPI検証先も保持します。
全Stacksを一括importする構成ではありません。

## コードと証明状態

### 証明済みの正規形と逆構成

[`NcCubic/Completion.lean`](NcCubic/Completion.lean) の
`NcCubic.theorem113 : NcCubic.Geometry.GeometricClassificationStatement` が、
実際の非零Poisson双ベクトルの正規形と逆方向を証明します。
任意の双ベクトルの標準表示、元の外積三乗との複素線形同型、Jacobi持上げ、
全開集合上の括弧比較まで接続し、この分類に必要な19課題を証明しました。
アフィン分類 `theorem113_affine` も保持しています。

対象は代数的な切断で、Poisson条件は標準的な誘導括弧のJacobi恒等式で定義します。
分類の最終型と実際の証明依存は参照版に対して独立レビュー済みです。

- `NcCubic/Statement.lean`：仮定・座標変換・ブロック正規形と、アフィン分類の
  **目標命題の定義**。この定義自体は分類定理の証明ではありません。
- `NcCubic/Jacobian.lean`：三方向のJacobian括弧の基本恒等式。
- `NcCubic/LieObstruction.lean`：分類参照版の式(3.2)から共通零点を得る補題。
- `blueprint/tasks.json`：依存関係、各課題の受入条件、現在の状態。
- `scripts/Audit.lean`：プロジェクト内の全公開宣言の推移的な公理依存を検査。

全てのプロダクションLeanファイルを `NcCubic.lean` からimportします。
未証明の部分を `sorry` や独自公理で通す方式は採りません。

## 保存と運用

このリポジトリの現行ファイルだけで作業を再開できる構成です。
通常の保存には main への直接のコミットと push を使います。GitHub Actions の追加・起動は行いません。
Codexは `AGENTS.md` に従い、小さい証明単位で検証・保存し、次の課題へ進みます。
同梱の分類参照版は変更せず、SHA-256 を `paper/source.json` に記録しています。
既存論文の内容、今回確認した数学、Leanで検証した命題は区別します。

## Verso Blueprint

日本語の数学的本文を [`blueprint/verso`](blueprint/verso/README.md) に置く。
分類を扱う3章に続き、`Classical.lean` で A-v66 への拡張を扱う。
各課題の主張・仮定・依存関係と Lean での証明状態を区別して記す。
`leanprover/verso-blueprint` の固定版で、数式・依存グラフ・進捗表・
証明済みLean宣言へのリンクを生成する。ルートで `bash scripts/build_blueprint.sh` を実行すると、
HTML と LuaLaTeX 製 PDF を同時生成する。PDF のためには MacTeX / TeX Live の
`lualatex`・`kpsewhich`・`luatexja` と Verso が要求する TeX パッケージが必要である。
証明ライブラリとは独立したpackageで、GitHub Actionsによる公開は設定していない。
全体ビルド・HTML・日本語PDF生成の検証は [STATUS](docs/STATUS.md) を参照する。
作業環境のTeX補完手順は [TEX_RUNTIME](docs/TEX_RUNTIME.md) に記載する。

### 単一コマンドのデフォルトビルド

Lean 4.35.0、Lake と上記の TeX 環境を用意し、ルートで `lake build` を実行します。

1. `NcCubic` のビルド
2. ソース整合性チェック、プロジェクト全宣言の公理監査
3. `blueprint/tasks.json` と Verso の依存関係照合
4. Axiom Stacks のKoszulアダプターの個別ビルド・公理監査
5. Verso Blueprint のHTMLとLuaLaTeX製PDFの生成、および両出力の存在チェック

`integrations/stacks` と `blueprint/verso` の
`packagesDir = "../../.lake/packages"` により、固定したGit checkout・コンパイル済み
Mathlib/Stacks・Verso依存をルートと共有する。各 workspace 固有の `.lake/build`、
HTML・PDF 出力、および検証ターゲットは独立である。
既存の旧キャッシュを捨てずに共通側へ引き継ぐには、実行中のビルド終了後、
`python3 scripts/reuse_legacy_builds.py` で対象を確認し、
`python3 scripts/reuse_legacy_builds.py --apply` で移行できる。
旧ディレクトリは自動削除されない。移行後の正常ビルドを確認してから不要な
旧キャッシュを整理する。共有には同一固定 SHA、root workspace、同一 toolchain が必要。
`python3 scripts/dependency_info.py shared-check` で、ビルド前にも
3 workspace の lockfile・設定・共有 SHA の整合性だけを検査できる。

生成先はHTMLが `blueprint/verso/_out/site/html-multi/index.html`、
PDFが `blueprint/verso/_out/site/pdf/main.pdf`。PDF の元となる生成 TeX は
`blueprint/verso/_out/site/tex/main.tex` に保存される。
PDF は静的な印刷版で、依存グラフの対話操作はHTML版に残る。

実装は `lakefile.lean` のデフォルト `fullProject` ターゲットと
`scripts/full_build.sh`。下位のLakeコマンドには明示的なターゲットを
指定しているので、デフォルトターゲットを再帰起動しません。

開発中にLeanソースだけを速く検証するには `lake build NcCubic`。
最初の `lake build` では Verso 等の追加依存の取得にネットワークが必要です。
以後も依存の取得・ビルド・監査・組版の結果を区別して記録します。
リポジトリ名は `uedakazushi/nc-cubic-lean`、名前空間は `NcCubic`、Lake のパッケージ名は `nc_cubic` です。
