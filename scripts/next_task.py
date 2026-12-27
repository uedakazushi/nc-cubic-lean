#!/usr/bin/env python3
"""Print the ready proof tasks in the current research priority order."""
import json
from pathlib import Path

root = Path(__file__).resolve().parents[1]
data = json.loads((root / 'blueprint/tasks.json').read_text())
tasks = {task['id']: task for task in data['tasks']}
ready = sorted(
    (task for task in tasks.values()
     if task['status'] != 'proved'
     and all(tasks[dep]['status'] == 'proved' for dep in task['depends_on'])),
    key=lambda task: (task.get('priority', 100), task['id']))
if ready:
    for i, task in enumerate(ready, 1):
        label = task.get('source_label') or ('補助課題' if 'source_label' in task else '分類')
        print(f"{i}. {task['id']} [{label}] {task['title']}")
        print(f"   Acceptance: {task['acceptance']}")
elif tasks and all(task['status'] == 'proved' for task in tasks.values()):
    print(f'台帳の全{len(tasks)}課題に証明が登録されています。')
    print('再検証には lake build、bash scripts/check.sh --normal-form、'
          'bash scripts/check.sh --complete を実行してください。')
else:
    print('着手可能な課題がありません。未証明の依存関係を確認してください。')
