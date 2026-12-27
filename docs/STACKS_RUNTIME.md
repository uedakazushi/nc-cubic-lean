# Lean と Stacks の実行環境

2026-12-27

通常の手順は [README](../README.md) を参照してください。以下の二つの
対処は独立しています。いずれも明示的に選んだときだけ適用します。

## Linux のファイルマッピング上限と Verso

依存先が増えると、一つの Lean プロセスでメモリにマップするファイル数が
Linux の上限を超える場合があります。今回の環境では
`/proc/sys/vm/max_map_count` が 65530 で、存在する別々の
`.olean.private` ファイルなどに対して `failed to read file` が出ました。
まず固定版・ファイルの存在・容量・権限を確認してください。

本体の監査は Lean の `module` 形式で行います。外部モジュールの
公開定理には Lean が保存時に計算した推移的な公理依存を使います。
定理の種別を検査するときは、対象ライブラリの直接のプロジェクト内
依存を `import all` し、証明のない宣言では検査を通らないことを保ちます。
この変更の前後で同じ保存版の 12129 宣言の監査結果が一致しました。

最終の商スタックの依存を含むと、モジュール形式でも単独の
`lake env lean` は不要な外部の非公開データまで読み込み、証明の種別の
検査で上限に達しました。`std::bad_alloc` が出る場合もあります。
このため全ての監査に `lake lean` を使います。Lake はインポートを解析し、
モジュールごとに必要なファイルを指定した `--setup` を Lean に渡します。
対象プロジェクト内の `import all`、各定理の型と種別の検査、公理の許可集合は
変えていません。証明のビルドと監査には以下の共有ライブラリを使いません。

固定版の Verso Blueprint は従来の形式で全依存を読み込みます。
Linux で上限に当たる場合は、リポジトリ内の
[補助コード](../scripts/lean_small_regions.c) を確認の上、次のように指定できます。

```bash
source scripts/env.sh
NC_CUBIC_VERSO_SMALL_REGIONS=1 lake build
```

`scripts/build_blueprint.sh` 内の `lake exe vbp build` とその子プロセスでだけ、
一時ディレクトリでコンパイルした小さな共有ライブラリを `LD_PRELOAD` で
読み込みます。Linux の C コンパイラ、動的ローダー、`/proc/self/fd` を使います。
16 KiB 未満の `.ir.sig`、`.ir`、`.olean.server` に対する Lean の固定アドレスでの
マッピング要求を失敗として返すと、
[Lean 4.35.0 の標準読込処理](https://github.com/leanprover/lean4/blob/v4.35.0/src/library/module.cpp)
が通常のファイル読込に切り替わります。検証用の従来形式のインポートでは
77390 領域のうちマッピングを 38579 領域に抑え、全ファイルを読み込めました。
ヒープ使用量が増える場合があります。ビルド本体、定理種別の検査、公理監査には
この共有ライブラリを使用しません。OS の設定も変更しません。

## ビルド後の追加のカーネル検査

標準の完了判定は [研究方針](RESEARCH_PLAN.md) に記した三つのコマンドで行います。
追加でコンパイル済み証明を調べるときは、Lean 4.35.0 の
[LeanChecker](https://github.com/leanprover/lean4/blob/v4.35.0/src/LeanChecker.lean)
と同様、対象モジュールの `.olean.private` を含むデータの最後の部分を使います。
例として `lake env leanchecker -v NcCubic.PaperEllipticJacobian` で
当該モジュールの再検証に成功しました。

依存先を全て一つの環境に集めると、通常は別の環境にある自動生成補題の名前が衝突することがあります。
実際に一括検査では `Algebra.PreSubmersivePresentation.mk.congr_simp` の重複で停止しました。
依存の多いモジュールを単独の `leanchecker` に渡した場合にも、外部モジュールの
`.olean.private` の読み込みに失敗した例があります。

相対商の補足では、`90ce9f1` から追加・変更した28個の証明モジュールのうち、
`PolarRelativeIsoLeg` と `PolarRelativeIsoPresentation` を先に、残る26個を次に検査しました。
各組ごとにその組以外の直接の依存モジュールを `importModules` の
`OLeanLevel.exported` で読み込み、検査対象が初期環境に含まれないことを確認し、
対象の各モジュールの宣言を依存順に
[Lean.Kernel.Environment.replay](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Replay.lean)
へ渡しました。外部ライブラリの証明の再検証は含みません。

## 穿孔スペクトルの Picard 群に関する調査

線形化は [錐上の行列分解](../NcCubic/PolarDepthSplit.lean) により証明しました。
このため以下の Stacks 0F2I の依存先を分割する必要はありません。
別の証明方法を調べる際の再現手順を残します。

### 症状と対象

固定コミット `5ed82d14634e8d9576bb844c7bd4e3da66d450e7` の
`StacksFrontier.RingTheory.MilnorPatching.Relative` のコンパイル中に
メモリ不足でプロセスが終了しました。まずは並行ビルドを減らし、
`LEAN_NUM_THREADS=1` で試してください。このモジュールの後半では
テンソル積の同型を比較します。降下の議論から必要だったのは前半にある
押し出しと底変換の補題でした。

[補助スクリプト](../scripts/stacks_pushout.py) は、依存先のローカルな
チェックアウトで `Pushout`、`AlgebraSquare`、`Tensor` の三節を
そのまま `MilnorPatching.PushoutBaseChange` に分けます。
`MilnorPatching.Relative` はこのファイルを再公開し、
`AlgebraicGeometry.Descent.ModuleBaseChange` は分割した三節を直接読みます。
補題の名前・主張・証明はそのままで、固定リビジョン、ロックファイル、
Lean のカーネル検査やプロジェクトの公理監査も変更しません。
元ソースは Stacks の Apache License 2.0 に従います。変更箇所には
注記を付け、元のヘッダーを保持します。

### 適用と確認

固定依存の解決後、共有パッケージを使う他のビルドを止めてから、
リポジトリのルートで次を実行します。

```bash
source scripts/env.sh
bash scripts/resolve_deps.sh
python3 scripts/stacks_pushout.py --check
python3 scripts/stacks_pushout.py
python3 scripts/stacks_pushout.py --check
lake build StacksFrontier.AlgebraicGeometry.Descent.QcohCoalgebraTransfer
```

最後のコマンドで三節を使う降下の補題まで検証できます。その後、
必要なビルドを再実行します。`Stacks: repository has local changes` は
共有先の `.lake/packages/Stacks` にこの分割がある間に出る警告です。
元モジュール全体を直接要求する別のビルドにはこの操作は効きません。
このテストだけでは 0F2I やそれを使う定理のビルド完了も意味しません。

### 復元

ビルド終了後、次の操作で対象の二ファイルを固定版に戻し、
スクリプトが生成したファイルだけを削除できます。

```bash
python3 scripts/stacks_pushout.py --restore
python3 scripts/stacks_pushout.py --check
```

想定外のリビジョン、対象ファイルの独自変更、シンボリックリンクを
検出した場合は、適用・復元とも書き込み前に停止します。
