"""The rule by which a retried theory replaces the run it retries (shared by
corpus_merge_retry.py and corpus_export.py --merge-into): the retry is taken
when it finished more lemmas, i.e. has more rows that are not timeout or
error.  Stdlib only."""
import os
import shutil


def done(rows):
    return sum(1 for r in rows if r[2] not in ('timeout', 'error'))


def better(new_rows, old_rows):
    return old_rows is not None and done(new_rows) > done(old_rows)


def load_summary(path):
    """(header line, OrderedDict theory -> rows) of a summary.tsv."""
    import collections
    with open(path, encoding='utf-8') as f:
        lines = f.read().split('\n')
    rows = [l.split('\t') for l in lines[1:] if l]
    by = collections.OrderedDict()
    for r in rows:
        by.setdefault(r[0], []).append(r)
    return lines[0], by


def write_summary(path, head, by):
    with open(path + '.part', 'w', encoding='utf-8') as f:
        f.write(head + '\n')
        for rows in by.values():
            for r in rows:
                f.write('\t'.join(r) + '\n')
    os.replace(path + '.part', path)


def replace_dir(src, dst):
    """Put the directory src at dst (same file system), removing dst's old
    contents after the switch."""
    old = None
    if os.path.isdir(dst):
        old = dst + '.replaced'
        if os.path.isdir(old):
            shutil.rmtree(old)
        os.rename(dst, old)
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    os.rename(src, dst)
    if old:
        shutil.rmtree(old)
