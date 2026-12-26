#include "./page_table.h"

#include "./alloc.h"

namespace ᐸRuntimeᐳ
{
	PageTable::PageTable(): 
		root(nullptr), 
		last_insert_page(nullptr), last_contains_page(nullptr),
		last_insert_path(UINT64_MAX), last_contains_path(UINT64_MAX)
	{
		this->root = (void**)g_support_page_manager.allocate();
	}

	void PageTable::insertSlow(void* addr)
	{
		LevelIterator itr(addr, this->root);
		while(!itr.done()) {
			if(*itr.next == nullptr) {
				*itr.next = g_support_page_manager.allocate();
			}
			
			++itr;
		}

		this->last_insert_page = itr.itr;
		this->last_insert_path = PageTable::path(addr);

		*itr.next = (void*)1;
	}

	bool PageTable::containsSlow(void* addr)
	{
		if(!g_alloc_info.isAllocatedAddressQuickCheck(addr)) {
			return false;
		}

		LevelIterator itr(addr, this->root);
		while(!itr.done()) {
			if(*itr.next == nullptr) {
				return false;
			}
			
			++itr;
		}
		
		// although there is an early return path, we want to store the last
		// full path taken (down to the last page) as this is the most expensive
		this->last_contains_page = itr.itr;
		this->last_contains_path = PageTable::path(addr);

		return *itr.next == (void*)1;
	}
}
