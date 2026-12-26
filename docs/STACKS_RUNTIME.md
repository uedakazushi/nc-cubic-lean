# メモリが限られる環境での Stacks のビルド

2026-12-27

通常の手順は [README](../README.md) を参照してください。以下は穿孔スペクトルの
Picard 群に関する Stacks 0F2I の依存先を個別にビルドした際の記録です。
この操作は任意で、通常のビルドには組み込んでいません。

## 症状と対象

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

## 適用と確認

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

## 復元

ビルド終了後、次の操作で対象の二ファイルを固定版に戻し、
スクリプトが生成したファイルだけを削除できます。

```bash
python3 scripts/stacks_pushout.py --restore
python3 scripts/stacks_pushout.py --check
```

想定外のリビジョン、対象ファイルの独自変更、シンボリックリンクを
検出した場合は、適用・復元とも書き込み前に停止します。
