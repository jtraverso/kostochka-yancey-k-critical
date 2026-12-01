import json
src = json.load(open(r'C:\lean\hilton_hind\lake-manifest.json', encoding='utf-8'))
pk = [p for p in src['packages'] if p['scope'] == 'leanprover-community' or p['name'] == 'Cli']
groz = {"url": "https://github.com/jtraverso/grotzsch-ore", "type": "git", "subDir": None, "scope": "",
        "rev": "ff6d5123c06e4c99bb6074e0a72e8be8d595eefa", "name": "grotzsch",
        "manifestFile": "lake-manifest.json", "inputRev": "ff6d5123c06e4c99bb6074e0a72e8be8d595eefa",
        "inherited": False, "configFile": "lakefile.toml"}
pk.insert(1, groz)
src['packages'] = pk
src['name'] = 'ky_general'
json.dump(src, open(r'C:\lean\ky_general\lake-manifest.json', 'w', encoding='utf-8'), indent=1, ensure_ascii=False)
print([p['name'] for p in pk])
